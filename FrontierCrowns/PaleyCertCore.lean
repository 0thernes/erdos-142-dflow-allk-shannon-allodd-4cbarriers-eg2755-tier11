-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import FrontierCrowns.Core

/-!
# Pillar 4 Support Core: Zero-Mathlib `S₃`-Orbit-Ordered Bitmask Paley–Sárközy Verifier

Pure-kernel (`0 sorry`, `0 admit`, `0 native_decide`, `autoImplicit = false`) certificate
verification engine proving BOTH `ω(P_p) = m` (exact Paley clique number) AND
`α(P_p) = m` (exact maximum square-difference-free subset in `ℤ/pℤ`) for primes
`p ≡ 1 (mod 4)` via:
1. Single-`Nat` quadratic-residue bitmask `qrBits p` (O(1) bit-test membership);
2. Verified modular-inverse table `inv` & global minimum affine cross-ratio `S₃` orbit reduction;
3. Bitmask branch-and-bound coloring proof trees `CliqueRefuteTree` (`col classes` / `br v tIn tOut`).
-/

namespace FrontierCrowns.PaleyCertCore

open FrontierCrowns

/-! ### Section 1: Core Definitions & Modular Arithmetic Helpers -/

def IsQNR (p r : Nat) : Prop :=
  r % p ≠ 0 ∧ ¬ ∃ x : Nat, x < p ∧ (x * x) % p = r % p

def IsSqDiffFree (p : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ a ∈ A, a < p) ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ IsQR p ((a + p - b) % p)

def IsPaleyClique (p : Nat) (K : List Nat) : Prop :=
  K.Nodup ∧ (∀ a ∈ K, a < p) ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → IsQR p ((a + p - b) % p)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1; induction l1 with
  | nil => intro _ _ _; simp
  | cons a t ih =>
    intro l2 hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun (h : x = a) => hnd.1 (h ▸ hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have her : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]; have := List.length_pos_of_mem ha; omega
    simp only [List.length_cons]; omega

private theorem nodup_map_of_injOn {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
  intro l; induction l with
  | nil => intro _ _; simp
  | cons a t ih =>
    intro hnd hinj
    rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hnd.2 (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hnd.1 (hinj y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hfy ▸ hy)

private theorem ne_of_mem_erase_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α} {x b : α}, l.Nodup → b ∈ l.erase x → b ≠ x := by
  intro l; induction l with
  | nil => intro _ _ _ h; cases h
  | cons a t ih =>
    intro x b hnd hmem; rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax; rw [List.erase_cons_head] at hmem; intro h; subst h; exact hnd.1 hmem
    · rw [List.erase_cons_tail (by simp [hax])] at hmem
      rcases List.mem_cons.mp hmem with rfl | ht
      · exact hax
      · exact ih hnd.2 ht

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
      · exact h1
      · exfalso; exact ha (hp' ▸ Nat.gcd_dvd_right p a)
    exact hcop.dvd_of_dvd_mul_left h

theorem prime_mul_mod_eq_zero {p a b : Nat} (hp : IsPrimeNat p)
    (h : (a * b) % p = 0) : a % p = 0 ∨ b % p = 0 := by
  rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h) with h1 | h2
  · exact Or.inl (Nat.mod_eq_zero_of_dvd h1)
  · exact Or.inr (Nat.mod_eq_zero_of_dvd h2)

theorem mod_add_cancel_right {p x y z : Nat} (hp : 0 < p) (hx : x < p) (hy : y < p)
    (h : (x + z) % p = (y + z) % p) : x = y := by
  have h1 : (x + z % p) % p = (y + z % p) % p := by
    calc (x + z % p) % p = (x % p + (z % p) % p) % p := Nat.add_mod x (z % p) p
      _ = (x % p + z % p) % p := by rw [Nat.mod_mod]
      _ = (x + z) % p := (Nat.add_mod x z p).symm
      _ = (y + z) % p := h
      _ = (y % p + z % p) % p := Nat.add_mod y z p
      _ = (y % p + (z % p) % p) % p := by rw [Nat.mod_mod]
      _ = (y + z % p) % p := (Nat.add_mod y (z % p) p).symm
  have hz : z % p < p := Nat.mod_lt z hp
  by_cases c1 : x + z % p < p <;> by_cases c2 : y + z % p < p
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
  · have h2 : (y + z % p) % p = y + z % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt c1, h2] at h1; omega
  · have h2 : (x + z % p) % p = x + z % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2, Nat.mod_eq_of_lt c2] at h1; omega
  · have h2a : (x + z % p) % p = x + z % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2b : (y + z % p) % p = y + z % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2a, h2b] at h1; omega

theorem prime_mul_cancel_left {p a b c : Nat} (hp : IsPrimeNat p)
    (ha : a % p ≠ 0) (hb : b < p) (hc : c < p) (h : (a * b) % p = (a * c) % p) : b = c := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have haux : ∀ x y : Nat, x < p → y < p → y ≤ x → (a * x) % p = (a * y) % p → x = y := by
    intro x y hx hy hle heq
    have hsub : (a * (x - y)) % p = 0 := by
      have hmul : a * (x - y) + a * y = a * x := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      have h1 : (a * (x - y) + a * y) % p = (a * y) % p := by rw [hmul, heq]
      have h2 : (((a * (x - y)) % p) + a * y) % p = (0 + a * y) % p := by
        rw [Nat.add_mod ((a * (x - y)) % p), Nat.mod_mod, ← Nat.add_mod, h1, Nat.zero_add]
      exact mod_add_cancel_right hp_pos (Nat.mod_lt _ hp_pos) hp_pos h2
    rcases prime_mul_mod_eq_zero hp hsub with h0 | hxy
    · exact False.elim (ha h0)
    · rw [Nat.mod_eq_of_lt (by omega)] at hxy; omega
  rcases Nat.le_total b c with hbc | hcb
  · exact (haux c b hc hb hbc h.symm).symm
  · exact haux b c hb hc hcb h

private theorem prime_exists_inv {p a : Nat} (hp : IsPrimeNat p) (ha : a % p ≠ 0) :
    ∃ b : Nat, b < p ∧ (a * b) % p = 1 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let M := (List.range p).map (fun b => (a * b) % p)
  have hMnd : M.Nodup := nodup_map_of_injOn List.nodup_range (fun x hx y hy hxy =>
    prime_mul_cancel_left hp ha (List.mem_range.mp hx) (List.mem_range.mp hy) hxy)
  by_cases h1 : 1 ∈ M
  · rcases List.mem_map.mp h1 with ⟨b, hb, hfb⟩; exact ⟨b, List.mem_range.mp hb, hfb⟩
  · exfalso
    have hsub : ∀ x ∈ M, x ∈ (List.range p).erase 1 := fun x hx => by
      have hne : x ≠ 1 := fun h => h1 (h ▸ hx)
      rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      exact (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr (Nat.mod_lt _ hp_pos))
    have hle := nodup_length_le_of_subset hMnd hsub
    have h1mem : 1 ∈ List.range p := List.mem_range.mpr (by have := hp.1; omega)
    rw [List.length_map, List.length_range, List.length_erase_of_mem h1mem, List.length_range] at hle
    have := hp.1; omega

private theorem sq_mod_eq_iff {p x y : Nat} (hp : IsPrimeNat p) (hx : x < p) (hy : y < p)
    (h : (x * x) % p = (y * y) % p) : x = y ∨ x + y = p := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have haux : ∀ a b : Nat, a < p → b < p → b ≤ a → (a * a) % p = (b * b) % p → a = b ∨ a + b = p := by
    intro a b ha hb hba heq
    have hdiff : ((a - b) * (a + b)) % p = 0 := by
      have hid : (a - b) * (a + b) + b * b = a * a := by
        have h1 : (a - b) * a + b * a = a * a := by rw [← Nat.add_mul, Nat.sub_add_cancel hba]
        have h2 : (a - b) * b + b * b = a * b := by rw [← Nat.add_mul, Nat.sub_add_cancel hba]
        have hcomm : a * b = b * a := Nat.mul_comm a b
        rw [Nat.mul_add]; omega
      have h2 : (((a - b) * (a + b)) % p + b * b) % p = (0 + b * b) % p := by
        rw [Nat.add_mod ((a - b) * (a + b) % p), Nat.mod_mod, ← Nat.add_mod, hid, heq, Nat.zero_add]
      exact mod_add_cancel_right hp_pos (Nat.mod_lt _ hp_pos) hp_pos h2
    rcases prime_mul_mod_eq_zero hp hdiff with h1 | h2
    · left; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    · by_cases hab0 : a + b = 0
      · left; omega
      · right
        by_cases hlt : a + b < p
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · rw [Nat.mod_eq_sub_mod (show p ≤ a + b by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
  rcases Nat.le_total x y with hxy | hyx
  · rcases haux y x hy hx hxy h.symm with h1 | h2
    · exact Or.inl h1.symm
    · exact Or.inr (by omega)
  · exact haux x y hx hy hyx h

private theorem qr_mul_qr_is_qr {p a b : Nat} (hp : IsPrimeNat p)
    (ha : IsQR p a) (hb : IsQR p b) : IsQR p ((a * b) % p) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  rcases ha with ⟨ha0, x, _, hx⟩; rcases hb with ⟨hb0, y, _, hy⟩
  refine ⟨?_, (x * y) % p, Nat.mod_lt _ hp_pos, ?_⟩
  · rw [Nat.mod_mod]; intro h0
    rcases prime_mul_mod_eq_zero hp h0 with h | h
    · exact ha0 h
    · exact hb0 h
  · rw [Nat.mod_mod]
    calc ((x * y) % p * ((x * y) % p)) % p = (x * y * (x * y)) % p := by
            rw [Nat.mul_mod ((x * y) % p), Nat.mod_mod, ← Nat.mul_mod]
      _ = ((x * x) * (y * y)) % p := by congr 1; grind
      _ = ((x * x) % p * ((y * y) % p)) % p := Nat.mul_mod _ _ p
      _ = (a % p * (b % p)) % p := by rw [hx, hy]
      _ = (a * b) % p := (Nat.mul_mod a b p).symm

private theorem inv_qr_is_qr {p r ri : Nat} (hp : IsPrimeNat p)
    (hr : IsQR p r) (hinv : (r * ri) % p = 1) : IsQR p ri := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hri0 : ri % p ≠ 0 := by
    intro h0; have : (r * ri) % p = 0 := by rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
    omega
  obtain ⟨hr0, x, _, hx⟩ := hr
  have hx0 : x % p ≠ 0 := by
    intro h0; have : (x * x) % p = 0 := by rw [Nat.mul_mod, h0]; simp
    omega
  obtain ⟨xi, _, hxinv⟩ := prime_exists_inv hp hx0
  refine ⟨hri0, xi % p, Nat.mod_lt _ hp_pos, ?_⟩
  have hmul : (r * ((xi * xi) % p)) % p = (r * (ri % p)) % p := by
    have hL : (r * ((xi * xi) % p)) % p = (((x * xi) % p) * ((x * xi) % p)) % p := by
      have hA : (r * ((xi * xi) % p)) % p = (x * x * (xi * xi)) % p := by
        calc (r * ((xi * xi) % p)) % p = (r % p * (((xi * xi) % p) % p)) % p := Nat.mul_mod _ _ p
          _ = ((x * x) % p * ((xi * xi) % p)) % p := by rw [Nat.mod_mod, hx]
          _ = (x * x * (xi * xi)) % p := (Nat.mul_mod _ _ p).symm
      rw [hA, show x * x * (xi * xi) = (x * xi) * (x * xi) by grind, Nat.mul_mod (x * xi) (x * xi)]
    rw [hL, hxinv]
    have hR : (r * (ri % p)) % p = (r * ri) % p := by rw [Nat.mul_mod r (ri % p), Nat.mod_mod, ← Nat.mul_mod]
    rw [hR, hinv, Nat.one_mul, Nat.mod_eq_of_lt (by have := hp.1; omega)]
  have hxi_eq := prime_mul_cancel_left hp hr0 (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos) hmul
  rw [Nat.mul_mod (xi % p), Nat.mod_mod, ← Nat.mul_mod, hxi_eq]

theorem qnr_mul_qr_is_qnr {p g r : Nat} (hp : IsPrimeNat p)
    (hg : IsQNR p g) (hr : IsQR p r) : IsQNR p ((g * r) % p) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  obtain ⟨ri, _, hrinv⟩ := prime_exists_inv hp hr.1
  have hri_qr := inv_qr_is_qr hp hr hrinv
  have hgr0 : ((g * r) % p) % p ≠ 0 := by
    rw [Nat.mod_mod]; intro h0
    rcases prime_mul_mod_eq_zero hp h0 with h | h
    · exact hg.1 h
    · exact hr.1 h
  refine ⟨hgr0, fun hsq => ?_⟩
  have hprod := qr_mul_qr_is_qr hp ⟨hgr0, hsq⟩ hri_qr
  have hcancel : (((g * r) % p) * ri) % p = g % p := by
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, hrinv, Nat.mul_one, Nat.mod_mod]
  rw [hcancel] at hprod
  exact hg.2 (by simpa [Nat.mod_mod] using hprod.2)

private def qrList (p : Nat) : List Nat :=
  (List.range ((p - 1) / 2)).map (fun k => ((k + 1) * (k + 1)) % p)

private theorem qrList_nodup {p : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1) : (qrList p).Nodup := by
  unfold qrList
  refine nodup_map_of_injOn List.nodup_range (fun k1 hk1 k2 hk2 heq => ?_)
  have h1 := List.mem_range.mp hk1; have h2 := List.mem_range.mp hk2
  rcases sq_mod_eq_iff hp (by omega) (by omega) heq with h | h <;> omega

private theorem mem_qrList_iff {p r : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1) (hr : r < p) :
    r ∈ qrList p ↔ IsQR p r := by
  constructor
  · intro hmem; unfold qrList at hmem; rcases List.mem_map.mp hmem with ⟨k, hk, rfl⟩
    have hlt := List.mem_range.mp hk
    refine ⟨?_, k + 1, by omega, by rw [Nat.mod_mod]⟩
    intro h0; rw [Nat.mod_mod] at h0
    rcases prime_mul_mod_eq_zero hp h0 with h | h <;> (rw [Nat.mod_eq_of_lt (by omega)] at h; omega)
  · rintro ⟨hr0, x, hxp, hxsq⟩
    rw [Nat.mod_eq_of_lt hr] at hr0 hxsq
    have hx0 : x ≠ 0 := by intro h; subst h; simp at hxsq; omega
    unfold qrList
    by_cases hhalf : x ≤ (p - 1) / 2
    · exact List.mem_map.mpr ⟨x - 1, List.mem_range.mpr (by omega), by rw [show x - 1 + 1 = x by omega, hxsq]⟩
    · have hmir : (p - x) * (p - x) % p = (x * x) % p := by
        have hsum : (p - x) * (p - x) + 2 * x * p = p * p + x * x := by
          have h1 : (p - x) * p + x * p = p * p := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h2 : (p - x) * x + x * x = p * x := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h3 : (p - x) * (p - x) + (p - x) * x = (p - x) * p := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have hcomm : p * x = x * p := Nat.mul_comm p x
          have h2x : 2 * x * p = x * p + x * p := by rw [Nat.two_mul, Nat.add_mul]
          omega
        have hL : ((p - x) * (p - x) + 2 * x * p) % p = ((p - x) * (p - x)) % p := Nat.add_mul_mod_self_right ..
        have hR : (p * p + x * x) % p = (x * x) % p := by rw [Nat.add_comm, Nat.add_mul_mod_self_right]
        rw [← hL, hsum, hR]
      exact List.mem_map.mpr ⟨p - x - 1, List.mem_range.mpr (by omega), by rw [show p - x - 1 + 1 = p - x by omega, hmir, hxsq]⟩

private theorem qnr_mul_qnr_is_qr {p g r : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (hg : IsQNR p g) (hr : IsQNR p r) : IsQR p ((g * r) % p) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hrlt : r % p < p := Nat.mod_lt r hp_pos
  let Q := qrList p
  let gQ := Q.map (fun x => (g * x) % p)
  have hQnd : Q.Nodup := qrList_nodup hp hodd
  have hQlt : ∀ x ∈ Q, x < p := fun x hx => by
    unfold Q qrList at hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hp_pos
  have hgQnd : gQ.Nodup := nodup_map_of_injOn hQnd (fun x hx y hy hxy =>
    prime_mul_cancel_left hp hg.1 (hQlt x hx) (hQlt y hy) hxy)
  have hdisj : ∀ x ∈ Q, x ∉ gQ := fun x hx hxg => by
    rcases List.mem_map.mp hxg with ⟨q, hq, hxq⟩
    exact (hxq ▸ qnr_mul_qr_is_qnr hp hg ((mem_qrList_iff hp hodd (hQlt q hq)).mp hq)).2
      ((mem_qrList_iff hp hodd (hQlt x hx)).mp hx).2
  have hnd_all : (Q ++ gQ).Nodup := List.nodup_append.mpr ⟨hQnd, hgQnd, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hlen_all : (Q ++ gQ).length = p - 1 := by
    rw [List.length_append, List.length_map]; unfold Q qrList; rw [List.length_map, List.length_range]; omega
  have hr_mem : r % p ∈ Q ++ gQ := by
    by_cases hm : r % p ∈ Q ++ gQ
    · exact hm
    · exfalso
      let nz := (List.range (p - 1)).map (fun k => k + 1)
      have hsub : ∀ x ∈ Q ++ gQ, x ∈ nz.erase (r % p) := fun x hx => by
        have hne : x ≠ r % p := fun h => hm (h ▸ hx)
        refine (List.mem_erase_of_ne hne).mpr ?_
        have hxpos : 0 < x ∧ x < p := by
          rcases List.mem_append.mp hx with hq | hgq
          · have hqr := (mem_qrList_iff hp hodd (hQlt x hq)).mp hq
            have hxlt := hQlt x hq; have hne0 := hqr.1; rw [Nat.mod_eq_of_lt hxlt] at hne0; omega
          · rcases List.mem_map.mp hgq with ⟨q, hq, rfl⟩
            have hqnr := qnr_mul_qr_is_qnr hp hg ((mem_qrList_iff hp hodd (hQlt q hq)).mp hq)
            have hxlt := Nat.mod_lt (g * q) hp_pos; have hne0 := hqnr.1; rw [Nat.mod_eq_of_lt hxlt] at hne0; omega
        exact List.mem_map.mpr ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩
      have hle := nodup_length_le_of_subset hnd_all hsub
      have hrnz : r % p ∈ nz := List.mem_map.mpr ⟨r % p - 1, List.mem_range.mpr (by have := hr.1; omega), by have := hr.1; omega⟩
      rw [hlen_all, List.length_erase_of_mem hrnz] at hle
      simp only [nz, List.length_map, List.length_range] at hle
      have := hp.1; omega
  rcases List.mem_append.mp hr_mem with hq | hgq
  · exfalso; obtain ⟨_, x, hxp, hxsq⟩ := (mem_qrList_iff hp hodd hrlt).mp hq
    rw [Nat.mod_mod] at hxsq; exact hr.2 ⟨x, hxp, hxsq⟩
  · rcases List.mem_map.mp hgq with ⟨q, hq, hqeq⟩
    have hqr_q : IsQR p q := (mem_qrList_iff hp hodd (hQlt q hq)).mp hq
    have hgr_eq : (g * r) % p = ((g * g) % p * q) % p := by
      calc (g * r) % p = (g % p * (r % p)) % p := Nat.mul_mod g r p
        _ = (g % p * ((g * q) % p)) % p := by rw [← hqeq]
        _ = (g * (g * q)) % p := (Nat.mul_mod g (g * q) p).symm
        _ = ((g * g) * q) % p := by rw [Nat.mul_assoc]
        _ = ((g * g) % p * (q % p)) % p := Nat.mul_mod (g * g) q p
        _ = (((g * g) % p) % p * (q % p)) % p := by rw [Nat.mod_mod]
        _ = ((g * g) % p * q) % p := (Nat.mul_mod ((g * g) % p) q p).symm
    rw [hgr_eq]
    have hgg : IsQR p ((g * g) % p) := by
      refine ⟨?_, g % p, Nat.mod_lt _ hp_pos, ?_⟩
      · rw [Nat.mod_mod]; intro h0; rcases prime_mul_mod_eq_zero hp h0 with h | h <;> exact hg.1 h
      · rw [Nat.mod_mod, Nat.mul_mod (g % p), Nat.mod_mod, ← Nat.mul_mod]
    exact qr_mul_qr_is_qr hp hgg hqr_q

/-! ### Section 2: Single-`Nat` QR Bitmask (`qrBits p`) & Primality Checker -/

def isPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range (p - 2)).all (fun i => p % (i + 2) != 0)

theorem isPrimeNat_of_bool {p : Nat} (h : isPrimeBool p = true) : IsPrimeNat p := by
  unfold isPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, fun d hdvd => ?_⟩
  have hd_pos : 0 < d := by rcases hdvd with ⟨k, hk⟩; cases d with | zero => simp at hk; omega | succ _ => omega
  have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hdvd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases hp' : d = p
    · exact Or.inr hp'
    · exfalso
      have hmem := h.2 (d - 2) (by omega)
      rw [show d - 2 + 2 = d by omega] at hmem
      exact hmem (Nat.mod_eq_zero_of_dvd hdvd)

/-- Build a single `Nat` bitmask whose bit `r` is `1` iff `r ∈ qrList p`. -/
def listToBitmask : List Nat → Nat
  | [] => 0
  | x :: xs => (1 <<< x) ||| listToBitmask xs

theorem testBit_listToBitmask (L : List Nat) (r : Nat) :
    Nat.testBit (listToBitmask L) r = true ↔ r ∈ L := by
  induction L with
  | nil => simp [listToBitmask]
  | cons x xs ih =>
    simp only [listToBitmask, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    have hshift : Nat.testBit (1 <<< x) r = true ↔ r = x := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
      exact eq_comm
    rw [hshift, ih]

def qrBits (p : Nat) : Nat := listToBitmask (qrList p)

theorem testBit_qrBits_iff {p r : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1) (hr : r < p) :
    Nat.testBit (qrBits p) r = true ↔ IsQR p r := by
  unfold qrBits
  rw [testBit_listToBitmask, mem_qrList_iff hp hodd hr]

/-! ### Section 3: Affine Automorphisms & Paley / SqDiffFree Duality -/

private theorem diff_mod_sub_shift {p x y t : Nat} (hp : 0 < p) (_hx : x < p) (_hy : y < p) :
    (((x + t) % p) + p - ((y + t) % p)) % p = (x + p - y) % p := by
  have hxt := Nat.mod_lt (x + t) hp; have hyt := Nat.mod_lt (y + t) hp
  have hL : (((x + t) % p + p - (y + t) % p) + (y + t) % p) % p = (x + t) % p := by
    rw [show ((x + t) % p + p - (y + t) % p) + (y + t) % p = (x + t) % p + p by omega,
        Nat.add_mod_right, Nat.mod_mod]
  have hR : ((x + p - y) + (y + t)) % p = (x + t) % p := by
    rw [show (x + p - y) + (y + t) = (x + t) + p by omega, Nat.add_mod_right]
  have hsame : (((x + t) % p + p - (y + t) % p) % p + (y + t)) % p =
               ((x + p - y) % p + (y + t)) % p := by
    calc (((x + t) % p + p - (y + t) % p) % p + (y + t)) % p
        = ((((x + t) % p + p - (y + t) % p) % p) % p + (y + t) % p) % p := Nat.add_mod _ _ p
      _ = (((x + t) % p + p - (y + t) % p) % p + ((y + t) % p) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
      _ = (((x + t) % p + p - (y + t) % p) + (y + t) % p) % p := (Nat.add_mod _ _ p).symm
      _ = (x + t) % p := hL
      _ = ((x + p - y) + (y + t)) % p := hR.symm
      _ = ((x + p - y) % p + (y + t) % p) % p := Nat.add_mod _ _ p
      _ = (((x + p - y) % p) % p + (y + t) % p) % p := by rw [Nat.mod_mod]
      _ = ((x + p - y) % p + (y + t)) % p := (Nat.add_mod _ _ p).symm
  exact mod_add_cancel_right hp (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hsame

private theorem diff_mod_scale {p r x y : Nat} (hp : 0 < p) (_hx : x < p) (_hy : y < p) :
    (((r * x) % p) + p - ((r * y) % p)) % p = (r * ((x + p - y) % p)) % p := by
  have hrx := Nat.mod_lt (r * x) hp; have hry := Nat.mod_lt (r * y) hp
  have hL : (((r * x) % p + p - (r * y) % p) + (r * y) % p) % p = (r * x) % p := by
    rw [show ((r * x) % p + p - (r * y) % p) + (r * y) % p = (r * x) % p + p by omega,
        Nat.add_mod_right, Nat.mod_mod]
  have hR : (r * (x + p - y) + r * y) % p = (r * x) % p := by
    have hid : r * (x + p - y) + r * y = r * x + r * p := by
      have h1 : r * (x + p - y) + r * y = r * (x + p) := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_add] at h1; omega
    rw [hid, Nat.add_mul_mod_self_right]
  have hsame : (((r * x) % p + p - (r * y) % p) % p + r * y) % p =
               ((r * ((x + p - y) % p)) % p + r * y) % p := by
    have hLHS : (((r * x) % p + p - (r * y) % p) % p + r * y) % p = (r * x) % p := by
      calc (((r * x) % p + p - (r * y) % p) % p + r * y) % p
          = ((((r * x) % p + p - (r * y) % p) % p) % p + (r * y) % p) % p := Nat.add_mod _ _ p
        _ = (((r * x) % p + p - (r * y) % p) % p + ((r * y) % p) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
        _ = (((r * x) % p + p - (r * y) % p) + (r * y) % p) % p := (Nat.add_mod _ _ p).symm
        _ = (r * x) % p := hL
    have hRHS : ((r * ((x + p - y) % p)) % p + r * y) % p = (r * x) % p := by
      have hrm : (r * ((x + p - y) % p)) % p = (r * (x + p - y)) % p := by
        rw [Nat.mul_mod r ((x + p - y) % p), Nat.mod_mod, ← Nat.mul_mod]
      rw [hrm, Nat.add_mod ((r * (x + p - y)) % p), Nat.mod_mod, ← Nat.add_mod, hR]
    rw [hLHS, hRHS]
  exact mod_add_cancel_right hp (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hsame

theorem sqDiffFree_scale_qnr_to_clique {p g : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (hg : IsQNR p g) {A : List Nat} (hA : IsSqDiffFree p A) :
    IsPaleyClique p (A.map (fun x => (g * x) % p)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  refine ⟨nodup_map_of_injOn hA.1 (fun x hx y hy hxy => prime_mul_cancel_left hp hg.1 (hA.2.1 x hx) (hA.2.1 y hy) hxy),
          fun u hu => by rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hp_pos, ?_⟩
  intro u hu v hv huv
  rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
  rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h => huv (by rw [h])
  have hxlt := hA.2.1 x hx; have hylt := hA.2.1 y hy
  rw [diff_mod_scale hp_pos hxlt hylt]
  have hd0 : ((x + p - y) % p) % p ≠ 0 := by
    rw [Nat.mod_mod]; intro h0
    by_cases hle : y ≤ x
    · rw [show x + p - y = (x - y) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
  have hd_qnr : IsQNR p ((x + p - y) % p) := ⟨hd0, fun hsq => hA.2.2 x hx y hy hxy ⟨hd0, hsq⟩⟩
  exact qnr_mul_qnr_is_qr hp hodd hg hd_qnr

theorem paleyClique_scale_qnr_to_sqDiffFree {p g : Nat} (hp : IsPrimeNat p)
    (hg : IsQNR p g) {K : List Nat} (hK : IsPaleyClique p K) :
    IsSqDiffFree p (K.map (fun x => (g * x) % p)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  refine ⟨nodup_map_of_injOn hK.1 (fun x hx y hy hxy => prime_mul_cancel_left hp hg.1 (hK.2.1 x hx) (hK.2.1 y hy) hxy),
          fun u hu => by rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hp_pos, ?_⟩
  intro u hu v hv huv hqr
  rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
  rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h => huv (by rw [h])
  rw [diff_mod_scale hp_pos (hK.2.1 x hx) (hK.2.1 y hy)] at hqr
  exact (qnr_mul_qr_is_qnr hp hg (hK.2.2 x hx y hy hxy)).2 hqr.2

theorem paleyClique_affine {p a0 s : Nat} (hp : IsPrimeNat p) (_ha0 : a0 < p) (hs : IsQR p s)
    {K : List Nat} (hK : IsPaleyClique p K) :
    IsPaleyClique p (K.map (fun x => (s * ((x + (p - a0)) % p)) % p)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hshift : IsPaleyClique p (K.map (fun x => (x + (p - a0)) % p)) := by
    refine ⟨nodup_map_of_injOn hK.1 (fun x hx y hy hxy =>
              mod_add_cancel_right hp_pos (hK.2.1 x hx) (hK.2.1 y hy) hxy),
            fun u hu => by rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hp_pos, ?_⟩
    intro u hu v hv huv
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => huv (by rw [h])
    rw [diff_mod_sub_shift hp_pos (hK.2.1 x hx) (hK.2.1 y hy)]
    exact hK.2.2 x hx y hy hxy
  have hscale : IsPaleyClique p ((K.map (fun x => (x + (p - a0)) % p)).map (fun y => (s * y) % p)) := by
    refine ⟨nodup_map_of_injOn hshift.1 (fun x hx y hy hxy =>
              prime_mul_cancel_left hp hs.1 (hshift.2.1 x hx) (hshift.2.1 y hy) hxy),
            fun u hu => by rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hp_pos, ?_⟩
    intro u hu v hv huv
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => huv (by rw [h])
    rw [diff_mod_scale hp_pos (hshift.2.1 x hx) (hshift.2.1 y hy)]
    exact qr_mul_qr_is_qr hp hs (hshift.2.2 x hx y hy hxy)
  rw [List.map_map] at hscale
  exact hscale

/-! ### Section 4: Bitmask `CliqueRefuteTree` Verifier & Soundness -/

inductive CliqueRefuteTree
  | col (classes : List Nat)
  | br (v : Nat) (tIn tOut : CliqueRefuteTree)

def isIndepMask (adj : List Nat) (cls : Nat) : Bool :=
  let rec go (i : Nat) : List Nat → Bool
    | [] => true
    | row :: rest =>
        (if Nat.testBit cls i then (cls &&& row) == 0 else true) && go (i + 1) rest
  go 0 adj

def unionMasks : List Nat → Nat
  | [] => 0
  | c :: cs => c ||| unionMasks cs

def verifyTree (adj : List Nat) : Nat → Nat → CliqueRefuteTree → Bool
  | k, mask, .col classes =>
      decide (classes.length < k) &&
      ((mask &&& unionMasks classes) == mask) &&
      classes.all (isIndepMask adj)
  | k, mask, .br v tIn tOut =>
      let adjV := adj[v]?.getD 0
      verifyTree adj (k - 1) (mask &&& adjV) tIn &&
      verifyTree adj k (mask &&& (mask ^^^ (1 <<< v))) tOut

private theorem isIndepMask_go_sound (cls : Nat) :
    ∀ (i : Nat) (rows : List Nat), isIndepMask.go cls i rows = true →
      ∀ (j : Nat) (hj : j < rows.length), Nat.testBit cls (i + j) = true →
        (cls &&& rows[j]'hj) = 0
  | _, [], _, _, hj, _ => by simp at hj
  | i, row :: rest, hok, 0, _, hbit => by
      simp only [isIndepMask.go, Bool.and_eq_true] at hok
      have h1 := hok.1
      rw [Nat.add_zero] at hbit
      simp only [hbit, ↓reduceIte, beq_iff_eq] at h1
      exact h1
  | i, row :: rest, hok, j + 1, hj, hbit => by
      simp only [isIndepMask.go, Bool.and_eq_true] at hok
      have hstep := isIndepMask_go_sound cls (i + 1) rest hok.2 j (by simp at hj; omega)
        (by rwa [show i + 1 + j = i + (j + 1) by omega])
      exact hstep

private theorem isIndepMask_at_most_one {adj : List Nat} {cls : Nat}
    (hind : isIndepMask adj cls = true)
    {K : List Nat} (_hnd : K.Nodup)
    (hlt : ∀ x ∈ K, x < adj.length)
    (hadj : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → Nat.testBit (adj[x]?.getD 0) y = true) :
    ∀ x ∈ K, ∀ y ∈ K, Nat.testBit cls x = true → Nat.testBit cls y = true → x = y := by
  intro x hx y hy hbx hby
  by_cases hxy : x = y
  · exact hxy
  · exfalso
    have hxlt := hlt x hx
    have hzero := isIndepMask_go_sound cls 0 adj hind x hxlt (by rwa [Nat.zero_add])
    have hadjxy := hadj x hx y hy hxy
    rw [List.getElem?_eq_getElem hxlt, Option.getD_some] at hadjxy
    have htb : Nat.testBit (cls &&& adj[x]) y = false := by rw [hzero]; exact Nat.zero_testBit y
    rw [Nat.testBit_and, hby, hadjxy] at htb
    exact Bool.noConfusion htb

private theorem testBit_mask_union {mask u v : Nat}
    (hcov : (mask &&& u) = mask) (hm : Nat.testBit mask v = true) :
    Nat.testBit u v = true := by
  have h := congrArg (fun n => Nat.testBit n v) hcov
  rw [Nat.testBit_and, hm, Bool.true_and] at h
  exact h

private theorem coloring_refutes_clique {adj : List Nat} :
    ∀ (classes : List Nat) (k mask : Nat),
      classes.length < k →
      (mask &&& unionMasks classes) = mask →
      classes.all (isIndepMask adj) = true →
      ∀ K : List Nat, K.Nodup → k ≤ K.length →
        (∀ x ∈ K, x < adj.length) →
        (∀ x ∈ K, Nat.testBit mask x = true) →
        (∀ x ∈ K, ∀ y ∈ K, x ≠ y → Nat.testBit (adj[x]?.getD 0) y = true) →
        False
  | [], k, mask, hlen, hcov, _, K, _, hKlen, _, hKmask, _ => by
      simp only [unionMasks, Nat.and_zero] at hcov
      cases K with
      | nil => simp at hlen hKlen; omega
      | cons x xs =>
        have hx := hKmask x (List.mem_cons_self ..)
        rw [← hcov] at hx; simp at hx
  | c :: cs, k, mask, hlen, hcov, hall, K, hKnd, hKlen, hKlt, hKmask, hKadj => by
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have hcl_lt : cs.length < k - 1 := by simp at hlen; omega
      -- At most one element of K lies in c; remove it if present!
      let restMask := mask &&& unionMasks cs
      have hrest_cov : (restMask &&& unionMasks cs) = restMask := by
        dsimp only [restMask]; rw [Nat.and_assoc, Nat.and_self]
      by_cases hex : ∃ x ∈ K, Nat.testBit c x = true
      · obtain ⟨x0, hx0K, hx0c⟩ := hex
        let K' := K.erase x0
        have hK'nd : K'.Nodup := List.Nodup.erase x0 hKnd
        have hK'len : k - 1 ≤ K'.length := by
          dsimp only [K']; have := List.length_erase_of_mem hx0K; omega
        have hK'lt : ∀ y ∈ K', y < adj.length := fun y hy => hKlt y (List.mem_of_mem_erase hy)
        have hK'adj : ∀ y ∈ K', ∀ z ∈ K', y ≠ z → Nat.testBit (adj[y]?.getD 0) z = true :=
          fun y hy z hz hyz => hKadj y (List.mem_of_mem_erase hy) z (List.mem_of_mem_erase hz) hyz
        have hK'mask : ∀ y ∈ K', Nat.testBit restMask y = true := by
          intro y hy
          have hyK := List.mem_of_mem_erase hy
          have hyne : y ≠ x0 := ne_of_mem_erase_nodup hKnd hy
          have hym := hKmask y hyK
          have hyu := testBit_mask_union hcov hym
          simp only [unionMasks, Nat.testBit_or, Bool.or_eq_true] at hyu
          have hy_not_c : Nat.testBit c y ≠ true := fun hyc =>
            hyne (isIndepMask_at_most_one hall.1 hKnd hKlt hKadj y hyK x0 hx0K hyc hx0c)
          have hy_cs : Nat.testBit (unionMasks cs) y = true := by
            rcases hyu with h1 | h2
            · exact absurd h1 hy_not_c
            · exact h2
          dsimp only [restMask]; rw [Nat.testBit_and, hym, hy_cs]; rfl
        exact coloring_refutes_clique cs (k - 1) restMask hcl_lt hrest_cov hall.2
          K' hK'nd hK'len hK'lt hK'mask hK'adj
      · have hK'mask : ∀ y ∈ K, Nat.testBit restMask y = true := by
          intro y hy
          have hym := hKmask y hy
          have hyu := testBit_mask_union hcov hym
          simp only [unionMasks, Nat.testBit_or, Bool.or_eq_true] at hyu
          have hy_cs : Nat.testBit (unionMasks cs) y = true := by
            rcases hyu with h1 | h2
            · exact absurd ⟨y, hy, h1⟩ hex
            · exact h2
          dsimp only [restMask]; rw [Nat.testBit_and, hym, hy_cs]; rfl
        exact coloring_refutes_clique cs (k - 1) restMask hcl_lt hrest_cov hall.2
          K hKnd (by omega) hKlt hK'mask hKadj

theorem verifyTree_sound {adj : List Nat} :
    ∀ (t : CliqueRefuteTree) (k mask : Nat),
      verifyTree adj k mask t = true →
      ∀ K : List Nat, K.Nodup → k ≤ K.length →
        (∀ x ∈ K, x < adj.length) →
        (∀ x ∈ K, Nat.testBit mask x = true) →
        (∀ x ∈ K, ∀ y ∈ K, x ≠ y → Nat.testBit (adj[x]?.getD 0) y = true) →
        False
  | .col classes, k, mask, hv, K, hnd, hlen, hlt, hmask, hadj => by
      simp only [verifyTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
      exact coloring_refutes_clique classes k mask hv.1.1 hv.1.2 hv.2 K hnd hlen hlt hmask hadj
  | .br v tIn tOut, k, mask, hv, K, hnd, hlen, hlt, hmask, hadj => by
      simp only [verifyTree, Bool.and_eq_true] at hv
      by_cases hvK : v ∈ K
      · let K' := K.erase v
        have hK'nd : K'.Nodup := List.Nodup.erase v hnd
        have hK'len : k - 1 ≤ K'.length := by dsimp only [K']; have := List.length_erase_of_mem hvK; omega
        have hK'lt : ∀ x ∈ K', x < adj.length := fun x hx => hlt x (List.mem_of_mem_erase hx)
        have hK'adj : ∀ x ∈ K', ∀ y ∈ K', x ≠ y → Nat.testBit (adj[x]?.getD 0) y = true :=
          fun x hx y hy hxy => hadj x (List.mem_of_mem_erase hx) y (List.mem_of_mem_erase hy) hxy
        have hK'mask : ∀ x ∈ K', Nat.testBit (mask &&& adj[v]?.getD 0) x = true := by
          intro x hx
          have hxK := List.mem_of_mem_erase hx
          have hxne := ne_of_mem_erase_nodup hnd hx
          rw [Nat.testBit_and, hmask x hxK, hadj v hvK x hxK hxne.symm]; rfl
        exact verifyTree_sound tIn (k - 1) (mask &&& adj[v]?.getD 0) hv.1 K' hK'nd hK'len hK'lt hK'mask hK'adj
      · have hKmask' : ∀ x ∈ K, Nat.testBit (mask &&& (mask ^^^ (1 <<< v))) x = true := by
          intro x hx
          have hxne : x ≠ v := fun h => hvK (h ▸ hx)
          have hxm := hmask x hx
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, hxm]
          have hne' : v ≠ x := hxne.symm
          simp [hne']
        exact verifyTree_sound tOut k (mask &&& (mask ^^^ (1 <<< v))) hv.2 K hnd hlen hlt hKmask' hadj

/-! ### Section 5: Verified Inverse Table, `S₃` Orbit-Minimum Reduction & Master Wrapper -/

def checkInvTable (p : Nat) (inv : List Nat) : Bool :=
  (inv.length == p) &&
  (List.range (p - 1)).all (fun k =>
    let r := k + 1
    let ri := inv[r]?.getD 0
    (ri < p) && ((r * ri) % p == 1))

def invGet (inv : List Nat) (r : Nat) : Nat := inv[r]?.getD 0

private theorem checkInvTable_spec {p : Nat} {inv : List Nat}
    (hok : checkInvTable p inv = true) {r : Nat} (hr1 : 1 ≤ r) (hrp : r < p) :
    invGet inv r < p ∧ (r * invGet inv r) % p = 1 := by
  unfold checkInvTable at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
  have h := hok.2 (r - 1) (by omega)
  rw [show r - 1 + 1 = r by omega] at h
  exact h

def orbMin (p : Nat) (inv : List Nat) (c : Nat) : Nat :=
  let o1 := c
  let o2 := (p + 1 - c) % p
  let o3 := invGet inv c
  let o4 := invGet inv ((p + 1 - c) % p)
  let o5 := ((c + p - 1) * invGet inv c) % p
  let o6 := (c * invGet inv ((c + p - 1) % p)) % p
  min o1 (min o2 (min o3 (min o4 (min o5 o6))))

def candList (p qr : Nat) : List Nat :=
  (List.range p).filter (fun x => x != 0 && x != 1 && Nat.testBit qr x && Nat.testBit qr ((x + p - 1) % p))

def orbitSub (p qr : Nat) (inv : List Nat) (cand : List Nat) (c : Nat) : List Nat :=
  cand.filter (fun d => d != c && Nat.testBit qr ((d + p - c) % p) && decide (c ≤ orbMin p inv d))

def adjListOfSub (p qr : Nat) (sub : List Nat) : List Nat :=
  sub.map fun a =>
    let rec go (j : Nat) : List Nat → Nat
      | [] => 0
      | b :: bs =>
          let rest := go (j + 1) bs
          if a != b && Nat.testBit qr ((a + p - b) % p) then rest ||| (1 <<< j) else rest
    go 0 sub

private theorem adjListOfSub_go_testBit (p qr a : Nat) :
    ∀ (j : Nat) (bs : List Nat) (idx : Nat) (hlt : idx < bs.length),
      Nat.testBit (adjListOfSub.go p qr a j bs) (j + idx) = true ↔
        (a ≠ bs[idx]'hlt ∧ Nat.testBit qr ((a + p - bs[idx]'hlt) % p) = true)
  | _, [], _, hlt => by simp at hlt
  | j, b :: bs, 0, _ => by
      simp only [adjListOfSub.go, Nat.add_zero]
      have hrest_zero : ∀ (k : Nat) (L : List Nat) (pos : Nat), pos < k →
          Nat.testBit (adjListOfSub.go p qr a k L) pos = false := by
        intro k L
        induction L generalizing k with
        | nil => intro pos _; exact Nat.zero_testBit pos
        | cons x xs ih =>
          intro pos hpos
          simp only [adjListOfSub.go]
          split
          · rw [Nat.testBit_or, ih (k + 1) pos (by omega), Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
            simp [show k ≠ pos by omega]
          · exact ih (k + 1) pos (by omega)
      have hz := hrest_zero (j + 1) bs j (by omega)
      have hcond_iff : (a != b && Nat.testBit qr ((a + p - b) % p)) = true ↔
          (a ≠ b ∧ Nat.testBit qr ((a + p - b) % p) = true) := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      cases hc : (a != b && Nat.testBit qr ((a + p - b) % p))
      · simp only [Bool.false_eq_true, ↓reduceIte, hz]
        exact ⟨fun h => False.elim h, fun h => absurd (hcond_iff.mpr h) (by rw [hc]; decide)⟩
      · simp only [↓reduceIte, Nat.testBit_or, hz, Bool.false_or, Nat.shiftLeft_eq, Nat.one_mul,
                   Nat.testBit_two_pow, decide_true]
        exact ⟨fun _ => hcond_iff.mp hc, fun _ => trivial⟩
  | j, b :: bs, idx + 1, hlt => by
      simp only [adjListOfSub.go]
      have hih := adjListOfSub_go_testBit p qr a (j + 1) bs idx (by simp at hlt; omega)
      rw [show j + (idx + 1) = j + 1 + idx by omega]
      split
      · rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        have hne : j ≠ j + 1 + idx := by omega
        simp only [hne, decide_false, Bool.or_false]
        exact hih
      · exact hih

/-- Helper: minimum of a nonempty `List Nat`. -/
private def listMin : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: rest => min x (listMin (y :: rest))

private theorem listMin_mem : ∀ {L : List Nat}, L ≠ [] → listMin L ∈ L
  | [], h => absurd rfl h
  | [x], _ => by simp [listMin]
  | x :: y :: rest, _ => by
      simp only [listMin]
      by_cases hle : x ≤ listMin (y :: rest)
      · rw [Nat.min_eq_left hle]; exact List.mem_cons_self ..
      · rw [Nat.min_eq_right (by omega)]
        exact List.mem_cons_of_mem x (listMin_mem (by simp))

private theorem listMin_le : ∀ {L : List Nat} {z : Nat}, z ∈ L → listMin L ≤ z
  | [], _, h => by cases h
  | [x], z, h => by simp at h; subst h; exact Nat.le_refl _
  | x :: y :: rest, z, h => by
      simp only [listMin]
      rcases List.mem_cons.mp h with rfl | hrest
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (listMin_le hrest)

/-- Helper: index of an element `x ∈ L` (`findIdx`). -/
private def indexOf (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if y = x then 0 else 1 + indexOf x ys

private theorem indexOf_spec {x : Nat} : ∀ {L : List Nat}, x ∈ L →
    ∃ hlt : indexOf x L < L.length, L[indexOf x L] = x
  | [], h => by cases h
  | y :: ys, h => by
      by_cases hyx : y = x
      · subst hyx; refine ⟨by simp [indexOf], by simp [indexOf]⟩
      · have hmem : x ∈ ys := by rcases List.mem_cons.mp h with rfl | h'; exact absurd rfl hyx; exact h'
        obtain ⟨hlt, heq⟩ := indexOf_spec hmem
        refine ⟨by simp [indexOf, hyx]; omega, by simp only [indexOf, hyx, ↓reduceIte, Nat.add_comm 1, List.getElem_cons_succ]; exact heq⟩

/-- Affine cross-ratio `ratio p inv a b c = ((c + p - a) * inv[(b + p - a) % p]) % p`. -/
private def affineRatio (p : Nat) (inv : List Nat) (a b c : Nat) : Nat :=
  (((c + p - a) % p) * invGet inv ((b + p - a) % p)) % p

private theorem affineRatio_invariant {p a0 s u v w : Nat} {inv : List Nat}
    (hp : IsPrimeNat p) (hinv : checkInvTable p inv = true)
    (hs : s % p ≠ 0) (_ha0 : a0 < p) (hu : u < p) (hv : v < p) (hw : w < p) (huv : u ≠ v) :
    let φ := fun x => (s * ((x + (p - a0)) % p)) % p
    affineRatio p inv (φ u) (φ v) (φ w) = affineRatio p inv u v w := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let φ := fun x => (s * ((x + (p - a0)) % p)) % p
  have hdiff_phi : ∀ x y, x < p → y < p → (φ x + p - φ y) % p = (s * ((x + p - y) % p)) % p := by
    intro x y hx hy
    dsimp only [φ]
    rw [diff_mod_scale hp_pos (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos),
        diff_mod_sub_shift hp_pos hx hy]
  have hvu_pos : 1 ≤ (v + p - u) % p ∧ (v + p - u) % p < p := by
    refine ⟨?_, Nat.mod_lt _ hp_pos⟩
    by_cases hle : u ≤ v
    · rw [show v + p - u = (v - u) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hsvu_pos : 1 ≤ (φ v + p - φ u) % p ∧ (φ v + p - φ u) % p < p := by
    refine ⟨?_, Nat.mod_lt _ hp_pos⟩
    rw [hdiff_phi v u hv hu]
    by_cases hz : (s * ((v + p - u) % p)) % p = 0
    · rcases prime_mul_mod_eq_zero hp hz with h1 | h2
      · exact absurd h1 hs
      · rw [Nat.mod_mod] at h2; omega
    · omega
  have h1 := checkInvTable_spec hinv hvu_pos.1 hvu_pos.2
  have h2 := checkInvTable_spec hinv hsvu_pos.1 hsvu_pos.2
  -- Show (φ v - φ u) * (affineRatio (φ u) (φ v) (φ w)) ≡ (φ v - φ u) * (affineRatio u v w) mod p!
  apply prime_mul_cancel_left hp (a := (φ v + p - φ u) % p) (by rw [Nat.mod_eq_of_lt hsvu_pos.2]; omega)
    (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos)
  change ((φ v + p - φ u) % p * (((φ w + p - φ u) % p * invGet inv ((φ v + p - φ u) % p)) % p)) % p =
    ((φ v + p - φ u) % p * (((w + p - u) % p * invGet inv ((v + p - u) % p)) % p)) % p
  have hL : ((φ v + p - φ u) % p * (((φ w + p - φ u) % p * invGet inv ((φ v + p - φ u) % p)) % p)) % p =
      (φ w + p - φ u) % p := by
    rw [Nat.mul_mod_mod, show (φ v + p - φ u) % p * ((φ w + p - φ u) % p * invGet inv ((φ v + p - φ u) % p)) =
          (φ w + p - φ u) % p * ((φ v + p - φ u) % p * invGet inv ((φ v + p - φ u) % p)) by ac_rfl,
        Nat.mul_mod, h2.2, Nat.mul_one, Nat.mod_mod, Nat.mod_mod]
  have hR : ((φ v + p - φ u) % p * (((w + p - u) % p * invGet inv ((v + p - u) % p)) % p)) % p =
      (φ w + p - φ u) % p := by
    rw [hdiff_phi v u hv hu, hdiff_phi w u hw hu, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod,
        show s * ((v + p - u) % p) * ((w + p - u) % p * invGet inv ((v + p - u) % p)) =
          (s * ((w + p - u) % p)) * ((v + p - u) % p * invGet inv ((v + p - u) % p)) by ac_rfl,
        Nat.mul_mod, h1.2, Nat.mul_one, Nat.mod_mod]
  rw [hL, hR]

private theorem orbMin_ge_of_all_six {p c mstar : Nat} {inv : List Nat}
    (hp : IsPrimeNat p) (hinv : checkInvTable p inv = true)
    (hc1 : 1 < c) (hcp : c < p)
    (h01c : mstar ≤ affineRatio p inv 0 1 c)
    (h10c : mstar ≤ affineRatio p inv 1 0 c)
    (h0c1 : mstar ≤ affineRatio p inv 0 c 1)
    (h1c0 : mstar ≤ affineRatio p inv 1 c 0)
    (hc01 : mstar ≤ affineRatio p inv c 0 1)
    (hc10 : mstar ≤ affineRatio p inv c 1 0) :
    mstar ≤ orbMin p inv c := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hp2 : 2 ≤ p := hp.1
  have h1inv : invGet inv 1 = 1 := by
    have h := checkInvTable_spec hinv (by omega : 1 ≤ 1) (by omega)
    rw [Nat.one_mul, Nat.mod_eq_of_lt h.1] at h; exact h.2
  have hm1inv : invGet inv (p - 1) = p - 1 := by
    have h := checkInvTable_spec hinv (by omega : 1 ≤ p - 1) (by omega)
    have hsq : ((p - 1) * (p - 1)) % p = 1 := by
      have hid : (p - 1) * (p - 1) + 2 * p = p * p + 1 := by
        have h1 : (p - 1) * (p - 1) + (p - 1) = (p - 1) * p := by
          rw [show (p - 1) * (p - 1) + (p - 1) = (p - 1) * (p - 1 + 1) by rw [Nat.mul_add, Nat.mul_one],
              Nat.sub_add_cancel (by omega)]
        have h2 : (p - 1) * p + p = p * p := by
          rw [show (p - 1) * p + p = (p - 1 + 1) * p by rw [Nat.add_mul, Nat.one_mul],
              Nat.sub_add_cancel (by omega)]
        omega
      have hL : ((p - 1) * (p - 1) + 2 * p) % p = ((p - 1) * (p - 1)) % p := Nat.add_mul_mod_self_right ..
      have hR : (p * p + 1) % p = 1 := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp2]
      rw [← hL, hid, hR]
    apply prime_mul_cancel_left hp (a := p - 1) (by rw [Nat.mod_eq_of_lt (by omega)]; omega) h.1 (by omega)
    rw [h.2, hsq]
  -- Evaluate all 6 ratios!
  have e1 : affineRatio p inv 0 1 c = c := by
    unfold affineRatio
    rw [Nat.sub_zero, Nat.sub_zero, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt hcp, Nat.mod_eq_of_lt (by omega : 1 < p), h1inv, Nat.mul_one, Nat.mod_eq_of_lt hcp]
  have e2 : affineRatio p inv 1 0 c = (p + 1 - c) % p := by
    unfold affineRatio
    have h01 : (0 + p - 1) % p = p - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [h01, hm1inv]
    have hc1' : (c + p - 1) % p = c - 1 := by
      rw [show c + p - 1 = (c - 1) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hc1']
    have hneg : ((c - 1) * (p - 1)) % p = p + 1 - c := by
      have hid : (c - 1) * (p - 1) + (c - 1) = (c - 1) * p := by
        rw [show (c - 1) * (p - 1) + (c - 1) = (c - 1) * (p - 1 + 1) by rw [Nat.mul_add, Nat.mul_one],
            Nat.sub_add_cancel (by omega)]
      have h2 : (c - 1) * (p - 1) = (p + 1 - c) + (c - 2) * p := by
        have h3 : (c - 2) * p + p = (c - 1) * p := by
          rw [show (c - 2) * p + p = (c - 2 + 1) * p by rw [Nat.add_mul, Nat.one_mul], show c - 2 + 1 = c - 1 by omega]
        omega
      rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hneg, Nat.mod_eq_of_lt (by omega)]
  have e3 : affineRatio p inv 0 c 1 = invGet inv c := by
    unfold affineRatio
    rw [Nat.sub_zero, Nat.sub_zero, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt hcp, Nat.mod_eq_of_lt (by omega : 1 < p), Nat.one_mul]
    exact Nat.mod_eq_of_lt (checkInvTable_spec hinv (by omega) hcp).1
  have e4 : affineRatio p inv 1 c 0 = invGet inv ((p + 1 - c) % p) := by
    unfold affineRatio
    have h01 : (0 + p - 1) % p = p - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have hc1' : (c + p - 1) % p = c - 1 := by
      rw [show c + p - 1 = (c - 1) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h1mc : (p + 1 - c) % p = p + 1 - c := Nat.mod_eq_of_lt (by omega)
    rw [h01, hc1', h1mc]
    have hinv_neg : ((p - 1) * invGet inv (c - 1)) % p = invGet inv (p + 1 - c) := by
      have hi1 := checkInvTable_spec hinv (by omega : 1 ≤ c - 1) (by omega)
      have hi2 := checkInvTable_spec hinv (by omega : 1 ≤ p + 1 - c) (by omega)
      apply prime_mul_cancel_left hp (by rw [Nat.mod_eq_of_lt (by omega : p + 1 - c < p)]; omega)
        (Nat.mod_lt _ hp_pos) hi2.1
      rw [hi2.2, Nat.mul_mod_mod]
      have hprod : ((p + 1 - c) * (p - 1)) % p = c - 1 := by
        have h1 : (p + 1 - c) * (p - 1) + (p + 1 - c) = (p + 1 - c) * p := by
          rw [show (p + 1 - c) * (p - 1) + (p + 1 - c) = (p + 1 - c) * (p - 1 + 1) by rw [Nat.mul_add, Nat.mul_one],
              Nat.sub_add_cancel (by omega)]
        have h2 : (p + 1 - c) * (p - 1) = (c - 1) + (p - c) * p := by
          have h3 : (p - c) * p + p = (p + 1 - c) * p := by
            rw [show (p - c) * p + p = (p - c + 1) * p by rw [Nat.add_mul, Nat.one_mul], show p - c + 1 = p + 1 - c by omega]
          omega
        rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [← Nat.mul_assoc, Nat.mul_mod ((p + 1 - c) * (p - 1)), hprod, Nat.mul_mod_mod]
      exact hi1.2
    exact hinv_neg
  have e5 : affineRatio p inv c 0 1 = ((c + p - 1) * invGet inv c) % p := by
    unfold affineRatio
    have h0c : (0 + p - c) % p = p - c := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have h1c : (1 + p - c) % p = p + 1 - c := by rw [show 1 + p - c = p + 1 - c by omega, Nat.mod_eq_of_lt (by omega)]
    rw [h0c, h1c]
    have hi_c := checkInvTable_spec hinv (by omega : 1 ≤ c) hcp
    have hi_pc := checkInvTable_spec hinv (by omega : 1 ≤ p - c) (by omega)
    apply prime_mul_cancel_left hp (a := p - c) (by rw [Nat.mod_eq_of_lt (by omega : p - c < p)]; omega)
      (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos)
    have hL : ((p - c) * (((p + 1 - c) * invGet inv (p - c)) % p)) % p = p + 1 - c := by
      rw [Nat.mul_mod_mod, show (p - c) * ((p + 1 - c) * invGet inv (p - c)) =
            (p + 1 - c) * ((p - c) * invGet inv (p - c)) by ac_rfl,
          Nat.mul_mod, hi_pc.2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have hR : ((p - c) * (((c + p - 1) * invGet inv c) % p)) % p = p + 1 - c := by
      rw [Nat.mul_mod_mod]
      have hpc : (p - c) * (c + p - 1) % p = (c * (p + 1 - c)) % p := by
        have hid : (p - c) * (c + p - 1) + (c + 1) * p = c * (p + 1 - c) + p * p := by
          have h1 : (p - c) * (c + p - 1) + c * (c + p - 1) = p * (c + p - 1) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h2 : c * (p + 1 - c) + c * (c + p - 1) = c * (2 * p) := by
            rw [← Nat.mul_add, show p + 1 - c + (c + p - 1) = 2 * p by omega]
          have h3 : p * (c + p - 1) + p = p * (c + p) := by
            rw [show p * (c + p - 1) + p = p * (c + p - 1 + 1) by rw [Nat.mul_add, Nat.mul_one],
                show c + p - 1 + 1 = c + p by omega]
          have h4 : p * (c + p) = p * c + p * p := Nat.mul_add p c p
          have h5 : (c + 1) * p = c * p + p := by rw [Nat.add_mul, Nat.one_mul]
          have h6 : c * (2 * p) = c * p + c * p := by rw [Nat.two_mul, Nat.mul_add]
          have h7 : p * c = c * p := Nat.mul_comm p c
          omega
        have hmodL : ((p - c) * (c + p - 1) + (c + 1) * p) % p = ((p - c) * (c + p - 1)) % p :=
          Nat.add_mul_mod_self_right ..
        have hmodR : (c * (p + 1 - c) + p * p) % p = (c * (p + 1 - c)) % p :=
          Nat.add_mul_mod_self_right ..
        rw [← hmodL, hid, hmodR]
      rw [← Nat.mul_assoc, Nat.mul_mod ((p - c) * (c + p - 1)), hpc, ← Nat.mul_mod,
          show c * (p + 1 - c) * invGet inv c = (p + 1 - c) * (c * invGet inv c) by ac_rfl,
          Nat.mul_mod, hi_c.2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hL, hR]
  have e6 : affineRatio p inv c 1 0 = (c * invGet inv ((c + p - 1) % p)) % p := by
    unfold affineRatio
    have h0c : (0 + p - c) % p = p - c := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have h1c : (1 + p - c) % p = p + 1 - c := by rw [show 1 + p - c = p + 1 - c by omega, Nat.mod_eq_of_lt (by omega)]
    have hc1' : (c + p - 1) % p = c - 1 := by
      rw [show c + p - 1 = (c - 1) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h0c, h1c, hc1']
    have hi_1c := checkInvTable_spec hinv (by omega : 1 ≤ p + 1 - c) (by omega)
    have hi_c1 := checkInvTable_spec hinv (by omega : 1 ≤ c - 1) (by omega)
    apply prime_mul_cancel_left hp (a := p + 1 - c) (by rw [Nat.mod_eq_of_lt (by omega : p + 1 - c < p)]; omega)
      (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos)
    have hL : ((p + 1 - c) * (((p - c) * invGet inv (p + 1 - c)) % p)) % p = p - c := by
      rw [Nat.mul_mod_mod, show (p + 1 - c) * ((p - c) * invGet inv (p + 1 - c)) =
            (p - c) * ((p + 1 - c) * invGet inv (p + 1 - c)) by grind,
          Nat.mul_mod, hi_1c.2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have hR : ((p + 1 - c) * ((c * invGet inv (c - 1)) % p)) % p = p - c := by
      rw [Nat.mul_mod_mod]
      have hpc : ((p + 1 - c) * c) % p = ((c - 1) * (p - c)) % p := by
        have hid : (p + 1 - c) * c + (c - 1) * p = (c - 1) * (p - c) + c * p := by
          have h1 : (p + 1 - c) * c + c * c = (p + 1) * c := by
            rw [← Nat.add_mul, show p + 1 - c + c = p + 1 by omega]
          have h2 : (p + 1) * c = p * c + c := by rw [Nat.add_mul, Nat.one_mul]
          have h3 : (c - 1) * (p - c) + (c - 1) * c = (c - 1) * p := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have h4 : (c - 1) * c + c = c * c := by
            rw [show (c - 1) * c + c = (c - 1 + 1) * c by rw [Nat.add_mul, Nat.one_mul],
                Nat.sub_add_cancel (by omega)]
          have h6 : p * c = c * p := Nat.mul_comm p c
          omega
        have hmodL : ((p + 1 - c) * c + (c - 1) * p) % p = ((p + 1 - c) * c) % p := Nat.add_mul_mod_self_right ..
        have hmodR : ((c - 1) * (p - c) + c * p) % p = ((c - 1) * (p - c)) % p := Nat.add_mul_mod_self_right ..
        rw [← hmodL, hid, hmodR]
      rw [← Nat.mul_assoc, Nat.mul_mod ((p + 1 - c) * c), hpc, ← Nat.mul_mod,
          show (c - 1) * (p - c) * invGet inv (c - 1) = (p - c) * ((c - 1) * invGet inv (c - 1)) by ac_rfl,
          Nat.mul_mod, hi_c1.2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hL, hR]
  unfold orbMin; dsimp only
  rw [e1] at h01c; rw [e2] at h10c; rw [e3] at h0c1; rw [e4] at h1c0; rw [e5] at hc01; rw [e6] at hc10
  omega

/-- Prefix checker (prime, `p ≡ 1 mod 4`, QNR `g`, clique witness `Wclq`, inverse table `inv`). -/
def checkPaleyS3Prefix (p g m : Nat) (Wclq inv : List Nat) : Bool :=
  let qr := qrBits p
  isPrimeBool p && (p % 4 == 1) && (3 ≤ m) &&
  (0 < g) && (g < p) && !Nat.testBit qr g &&
  Wclq.Nodup && Wclq.all (fun a => a < p) && (Wclq.length == m) &&
  Wclq.all (fun a => Wclq.all (fun b => if a == b then true else Nat.testBit qr ((a + p - b) % p))) &&
  checkInvTable p inv

/-- Single `S₃`-orbit refutation checker for representative `c`. -/
def checkPaleyOrbit (p m : Nat) (inv : List Nat) (c : Nat) (t : CliqueRefuteTree) : Bool :=
  let qr := qrBits p
  let sub := orbitSub p qr inv (candList p qr) c
  verifyTree (adjListOfSub p qr sub) (m - 2) ((1 <<< sub.length) - 1) t

/-- Complete single-call checker for exact Paley–Sárközy `ω(P_p) = α(P_p) = m` via `S₃` orbit certificates. -/
def checkPaleyS3Cert (p g m : Nat) (Wclq : List Nat) (inv : List Nat)
    (certs : List (Nat × CliqueRefuteTree)) : Bool :=
  let qr := qrBits p
  let cand := candList p qr
  let reps := cand.filter (fun c => orbMin p inv c == c)
  checkPaleyS3Prefix p g m Wclq inv &&
  reps.all fun c =>
    match certs.find? (fun pr => pr.1 == c) with
    | none => false
    | some (_, t) => checkPaleyOrbit p m inv c t

/-- **MASTER SOUNDNESS THEOREM (SPLIT-ORBIT VERSION):**
    Proves BOTH exact Paley clique number `ω(P_p) = m` AND exact Sárközy maximum `α(P_p) = m`
    from `checkPaleyS3Prefix = true` plus per-representative `checkPaleyOrbit = true` certificates. -/
theorem exact_paley_of_s3_orbits {p g m : Nat} {Wclq inv : List Nat}
    (hpre : checkPaleyS3Prefix p g m Wclq inv = true)
    (horbits : ∀ c ∈ (candList p (qrBits p)).filter (fun c => orbMin p inv c == c),
      ∃ t : CliqueRefuteTree, checkPaleyOrbit p m inv c t = true) :
    ((IsPaleyClique p Wclq ∧ Wclq.length = m) ∧ (∀ K : List Nat, IsPaleyClique p K → K.length ≤ m)) ∧
    ((∃ W : List Nat, IsSqDiffFree p W ∧ W.length = m) ∧ (∀ A : List Nat, IsSqDiffFree p A → A.length ≤ m)) := by
  unfold checkPaleyS3Prefix at hpre; dsimp only at hpre
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hpre
  have hp := isPrimeNat_of_bool hpre.1.1.1.1.1.1.1.1.1.1
  have hp4 := hpre.1.1.1.1.1.1.1.1.1.2
  have hm3 := hpre.1.1.1.1.1.1.1.1.2
  have hg0 := hpre.1.1.1.1.1.1.1.2
  have hgp := hpre.1.1.1.1.1.1.2
  have hg_nqr := hpre.1.1.1.1.1.2
  have hWnd := hpre.1.1.1.1.2
  have hWlt := hpre.1.1.1.2
  have hWlen := hpre.1.1.2
  have hWadj := hpre.1.2
  have hinv := hpre.2
  have hodd : p % 2 = 1 := by omega
  have hp_pos : 0 < p := by have := hp.1; omega
  have hg_qnr : IsQNR p g := by
    refine ⟨by rw [Nat.mod_eq_of_lt hgp]; omega, fun hsq => ?_⟩
    have ht := (testBit_qrBits_iff hp hodd hgp).mpr ⟨by rw [Nat.mod_eq_of_lt hgp]; omega, hsq⟩
    rw [hg_nqr] at ht; exact Bool.noConfusion ht
  have hWclq : IsPaleyClique p Wclq := by
    rw [List.all_eq_true] at hWlt hWadj
    refine ⟨hWnd, fun a ha => of_decide_eq_true (hWlt a ha), fun a ha b hb hab => ?_⟩
    have h1 := List.all_eq_true.mp (hWadj a ha) b hb
    simp only [hab, ↓reduceIte] at h1
    exact (testBit_qrBits_iff hp hodd (Nat.mod_lt _ hp_pos)).mp h1
  -- Core Paley clique upper bound: ∀ K, IsPaleyClique p K → K.length ≤ m!
  have hclique_ub : ∀ K : List Nat, IsPaleyClique p K → K.length ≤ m := by
    intro K hK
    by_cases hle : K.length ≤ m
    · exact hle
    · exfalso
      have hKge3 : 3 ≤ K.length := by omega
      -- Collect all ratios of ordered distinct triples (a, b, c) in K
      let ratios := K.flatMap fun a => K.flatMap fun b => K.flatMap fun c =>
        if a ≠ b ∧ a ≠ c ∧ b ≠ c then [affineRatio p inv a b c] else []
      have hratios_ne : ratios ≠ [] := by
        cases K with
        | nil => simp at hKge3
        | cons a0 r1 =>
          cases r1 with
          | nil => simp at hKge3
          | cons a1 r2 =>
            cases r2 with
            | nil => simp at hKge3
            | cons a2 r3 =>
              have hnd := hK.1
              rw [List.nodup_cons, List.nodup_cons] at hnd
              have h01 : a0 ≠ a1 := fun h => hnd.1 (h ▸ List.mem_cons_self ..)
              have h02 : a0 ≠ a2 := fun h => hnd.1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have h12 : a1 ≠ a2 := fun h => hnd.2.1 (h ▸ List.mem_cons_self ..)
              intro heq
              have hmem : affineRatio p inv a0 a1 a2 ∈ ratios := by
                dsimp only [ratios]
                rw [List.mem_flatMap]; refine ⟨a0, List.mem_cons_self .., ?_⟩
                rw [List.mem_flatMap]; refine ⟨a1, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
                rw [List.mem_flatMap]; refine ⟨a2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), ?_⟩
                simp [h01, h02, h12]
              rw [heq] at hmem; cases hmem
      let mstar := listMin ratios
      have hmstar_mem : mstar ∈ ratios := listMin_mem hratios_ne
      dsimp only [ratios] at hmstar_mem
      rw [List.mem_flatMap] at hmstar_mem
      obtain ⟨a0, ha0K, hm1⟩ := hmstar_mem
      rw [List.mem_flatMap] at hm1
      obtain ⟨b0, hb0K, hm2⟩ := hm1
      rw [List.mem_flatMap] at hm2
      obtain ⟨c0, hc0K, hm3⟩ := hm2
      have hdist : a0 ≠ b0 ∧ a0 ≠ c0 ∧ b0 ≠ c0 := by
        by_cases h : a0 ≠ b0 ∧ a0 ≠ c0 ∧ b0 ≠ c0
        · exact h
        · simp [h] at hm3
      have hm3' : mstar = affineRatio p inv a0 b0 c0 := by
        simp only [hdist.1, hdist.2.1, hdist.2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, List.mem_singleton] at hm3
        exact hm3
      -- Normalize K via affine map φ(x) = ((x + (p - a0)) * inv[(b0 + p - a0) % p]) % p
      have ha0lt := hK.2.1 a0 ha0K; have hb0lt := hK.2.1 b0 hb0K; have hc0lt := hK.2.1 c0 hc0K
      let d0 := (b0 + p - a0) % p
      have hd0_qr : IsQR p d0 := hK.2.2 b0 hb0K a0 ha0K hdist.1.symm
      have hd0_pos : 1 ≤ d0 ∧ d0 < p := by
        have hlt := Nat.mod_lt (b0 + p - a0) hp_pos
        have hne := hd0_qr.1; rw [Nat.mod_eq_of_lt hlt] at hne; omega
      have hs_spec := checkInvTable_spec hinv hd0_pos.1 hd0_pos.2
      let s := invGet inv d0
      have hs_qr : IsQR p s := inv_qr_is_qr hp hd0_qr hs_spec.2
      let φ : Nat → Nat := fun x => (s * ((x + (p - a0)) % p)) % p
      let K' := K.map φ
      have hK' : IsPaleyClique p K' := paleyClique_affine hp ha0lt hs_qr hK
      have hphi_a0 : φ a0 = 0 := by
        dsimp only [φ]; rw [Nat.add_sub_of_le (by omega : a0 ≤ p), Nat.mod_self, Nat.mul_zero, Nat.zero_mod]
      have hphi_b0 : φ b0 = 1 := by
        dsimp only [φ]
        have hba : (b0 + (p - a0)) % p = d0 := by dsimp only [d0]; congr 1; omega
        rw [hba, Nat.mul_comm]; exact hs_spec.2
      have hphi_c0 : φ c0 = mstar := by
        rw [hm3']; unfold affineRatio; dsimp only [φ, s, d0]
        rw [show c0 + (p - a0) = c0 + p - a0 by omega, Nat.mul_comm]
      have h0K' : 0 ∈ K' := List.mem_map.mpr ⟨a0, ha0K, hphi_a0⟩
      have h1K' : 1 ∈ K' := List.mem_map.mpr ⟨b0, hb0K, hphi_b0⟩
      have hmK' : mstar ∈ K' := List.mem_map.mpr ⟨c0, hc0K, hphi_c0⟩
      have hK'ratios : ∀ x ∈ K', ∀ y ∈ K', ∀ z ∈ K', x ≠ y → x ≠ z → y ≠ z →
          mstar ≤ affineRatio p inv x y z := by
        intro x hx y hy z hz hxy hxz hyz
        rcases List.mem_map.mp hx with ⟨u, huK, rfl⟩
        rcases List.mem_map.mp hy with ⟨v, hvK, rfl⟩
        rcases List.mem_map.mp hz with ⟨w, hwK, rfl⟩
        have huv : u ≠ v := fun h => hxy (by rw [h])
        have huw : u ≠ w := fun h => hxz (by rw [h])
        have hvw : v ≠ w := fun h => hyz (by rw [h])
        rw [affineRatio_invariant hp hinv hs_qr.1 ha0lt (hK.2.1 u huK) (hK.2.1 v hvK) (hK.2.1 w hwK) huv]
        apply listMin_le
        dsimp only [ratios]
        rw [List.mem_flatMap]; refine ⟨u, huK, ?_⟩
        rw [List.mem_flatMap]; refine ⟨v, hvK, ?_⟩
        rw [List.mem_flatMap]; refine ⟨w, hwK, ?_⟩
        simp [huv, huw, hvw]
      have hphi_inj : ∀ x ∈ K, ∀ y ∈ K, φ x = φ y → x = y := fun x hx y hy hxy =>
        mod_add_cancel_right hp_pos (hK.2.1 x hx) (hK.2.1 y hy)
          (prime_mul_cancel_left hp hs_qr.1 (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos) hxy)
      have hm_ne0 : mstar ≠ 0 := fun h =>
        hdist.2.1.symm (hphi_inj c0 hc0K a0 ha0K (by rw [hphi_c0, hphi_a0, h]))
      have hm_ne1 : mstar ≠ 1 := fun h =>
        hdist.2.2.symm (hphi_inj c0 hc0K b0 hb0K (by rw [hphi_c0, hphi_b0, h]))
      have hmlt : mstar < p := hK'.2.1 mstar hmK'
      -- Show mstar ∈ cand and orbMin p inv mstar = mstar!
      have hm_cand : mstar ∈ candList p (qrBits p) := by
        unfold candList; rw [List.mem_filter]
        refine ⟨List.mem_range.mpr hmlt, ?_⟩
        have hqr0 : IsQR p mstar := by
          have := hK'.2.2 mstar hmK' 0 h0K' hm_ne0
          rwa [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hmlt] at this
        have hqr1 : IsQR p ((mstar + p - 1) % p) := hK'.2.2 mstar hmK' 1 h1K' hm_ne1
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
        exact ⟨⟨⟨hm_ne0, hm_ne1⟩, (testBit_qrBits_iff hp hodd hmlt).mpr hqr0⟩,
               (testBit_qrBits_iff hp hodd (Nat.mod_lt _ hp_pos)).mpr hqr1⟩
      have hm_orb : orbMin p inv mstar = mstar := by
        have hge := orbMin_ge_of_all_six hp hinv (by omega) hmlt
          (hK'ratios 0 h0K' 1 h1K' mstar hmK' (by decide) hm_ne0.symm hm_ne1.symm)
          (hK'ratios 1 h1K' 0 h0K' mstar hmK' (by decide) hm_ne1.symm hm_ne0.symm)
          (hK'ratios 0 h0K' mstar hmK' 1 h1K' hm_ne0.symm (by decide) hm_ne1)
          (hK'ratios 1 h1K' mstar hmK' 0 h0K' hm_ne1.symm (by decide) hm_ne0)
          (hK'ratios mstar hmK' 0 h0K' 1 h1K' hm_ne0 hm_ne1 (by decide))
          (hK'ratios mstar hmK' 1 h1K' 0 h0K' hm_ne1 hm_ne0 (by decide))
        have hle' : orbMin p inv mstar ≤ mstar := Nat.min_le_left _ _
        omega
      -- Retrieve certificate for mstar from horbits!
      have hm_rep : mstar ∈ (candList p (qrBits p)).filter (fun c => orbMin p inv c == c) := by
        rw [List.mem_filter]; exact ⟨hm_cand, by simp [hm_orb]⟩
      obtain ⟨tcert, hcert⟩ := horbits mstar hm_rep
      unfold checkPaleyOrbit at hcert; dsimp only at hcert
      let sub := orbitSub p (qrBits p) inv (candList p (qrBits p)) mstar
      let adj := adjListOfSub p (qrBits p) sub
      let B := ((K'.erase 0).erase 1).erase mstar
      have hB_nd : B.Nodup := List.Nodup.erase _ (List.Nodup.erase _ (List.Nodup.erase _ hK'.1))
      have hB_sub : ∀ d ∈ B, d ∈ sub := by
        intro d hd
        have hdm := ne_of_mem_erase_nodup (List.Nodup.erase _ (List.Nodup.erase _ hK'.1)) hd
        have hd1' := List.mem_of_mem_erase hd
        have hd1 := ne_of_mem_erase_nodup (List.Nodup.erase _ hK'.1) hd1'
        have hd0' := List.mem_of_mem_erase hd1'
        have hd0 := ne_of_mem_erase_nodup hK'.1 hd0'
        have hdK' := List.mem_of_mem_erase hd0'
        have hdlt := hK'.2.1 d hdK'
        have hd_cand : d ∈ candList p (qrBits p) := by
          unfold candList; rw [List.mem_filter]
          refine ⟨List.mem_range.mpr hdlt, ?_⟩
          have hqr0 : IsQR p d := by
            have := hK'.2.2 d hdK' 0 h0K' hd0
            rwa [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hdlt] at this
          have hqr1 : IsQR p ((d + p - 1) % p) := hK'.2.2 d hdK' 1 h1K' hd1
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
          exact ⟨⟨⟨hd0, hd1⟩, (testBit_qrBits_iff hp hodd hdlt).mpr hqr0⟩,
                 (testBit_qrBits_iff hp hodd (Nat.mod_lt _ hp_pos)).mpr hqr1⟩
        have hd_orb : mstar ≤ orbMin p inv d :=
          orbMin_ge_of_all_six hp hinv (by omega) hdlt
            (hK'ratios 0 h0K' 1 h1K' d hdK' (by decide) hd0.symm hd1.symm)
            (hK'ratios 1 h1K' 0 h0K' d hdK' (by decide) hd1.symm hd0.symm)
            (hK'ratios 0 h0K' d hdK' 1 h1K' hd0.symm (by decide) hd1)
            (hK'ratios 1 h1K' d hdK' 0 h0K' hd1.symm (by decide) hd0)
            (hK'ratios d hdK' 0 h0K' 1 h1K' hd0 hd1 (by decide))
            (hK'ratios d hdK' 1 h1K' 0 h0K' hd1 hd0 (by decide))
        have hd_qrm : IsQR p ((d + p - mstar) % p) := hK'.2.2 d hdK' mstar hmK' hdm
        unfold sub orbitSub; rw [List.mem_filter]
        refine ⟨hd_cand, ?_⟩
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
        exact ⟨⟨hdm, (testBit_qrBits_iff hp hodd (Nat.mod_lt _ hp_pos)).mpr hd_qrm⟩, hd_orb⟩
      have hB_len : m - 2 ≤ B.length := by
        have h1er : 1 ∈ K'.erase 0 := (List.mem_erase_of_ne (by decide)).mpr h1K'
        have hmer : mstar ∈ (K'.erase 0).erase 1 :=
          (List.mem_erase_of_ne hm_ne1).mpr ((List.mem_erase_of_ne hm_ne0).mpr hmK')
        have hl0 := List.length_erase_of_mem h0K'
        have hl1 := List.length_erase_of_mem h1er
        have hl2 := List.length_erase_of_mem hmer
        have hlK' : K'.length = K.length := List.length_map ..
        dsimp only [B]
        omega
      -- Map B to index list inside sub and feed to verifyTree_sound!
      let idxB := B.map (fun d => indexOf d sub)
      have hidx_nd : idxB.Nodup := nodup_map_of_injOn hB_nd (fun x hx y hy hxy => by
        obtain ⟨hxlt, hxeq⟩ := indexOf_spec (hB_sub x hx)
        obtain ⟨hylt, hyeq⟩ := indexOf_spec (hB_sub y hy)
        rw [← hxeq, ← hyeq]; simp [hxy])
      have hidx_len : m - 2 ≤ idxB.length := by rw [List.length_map]; exact hB_len
      have hadj_len : adj.length = sub.length := List.length_map ..
      have hidx_lt : ∀ i ∈ idxB, i < adj.length := by
        intro i hi; rcases List.mem_map.mp hi with ⟨d, hd, rfl⟩
        rw [hadj_len]; exact (indexOf_spec (hB_sub d hd)).1
      have hidx_mask : ∀ i ∈ idxB, Nat.testBit ((1 <<< sub.length) - 1) i = true := by
        intro i hi
        have hilt : i < sub.length := by rw [← hadj_len]; exact hidx_lt i hi
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; simp [hilt]
      have hidx_adj : ∀ i ∈ idxB, ∀ j ∈ idxB, i ≠ j → Nat.testBit (adj[i]?.getD 0) j = true := by
        intro i hi j hj hij
        rcases List.mem_map.mp hi with ⟨x, hxB, rfl⟩
        rcases List.mem_map.mp hj with ⟨y, hyB, rfl⟩
        have hxy : x ≠ y := fun h => hij (by rw [h])
        obtain ⟨hxlt, hxeq⟩ := indexOf_spec (hB_sub x hxB)
        obtain ⟨hylt, hyeq⟩ := indexOf_spec (hB_sub y hyB)
        dsimp only [adj, adjListOfSub]
        rw [List.getElem?_map, List.getElem?_eq_getElem hxlt, Option.map_some, Option.getD_some, hxeq]
        have htb := adjListOfSub_go_testBit p (qrBits p) x 0 sub (indexOf y sub) hylt
        rw [Nat.zero_add, hyeq] at htb
        apply htb.mpr
        have hxK' := List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hxB))
        have hyK' := List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hyB))
        exact ⟨hxy, (testBit_qrBits_iff hp hodd (Nat.mod_lt _ hp_pos)).mpr (hK'.2.2 x hxK' y hyK' hxy)⟩
      exact verifyTree_sound tcert (m - 2) ((1 <<< sub.length) - 1) hcert
        idxB hidx_nd hidx_len hidx_lt hidx_mask hidx_adj
  -- Assemble BOTH Paley clique exactness AND SqDiffFree exactness!
  refine ⟨⟨⟨hWclq, hWlen⟩, hclique_ub⟩, ?_, ?_⟩
  · exact ⟨Wclq.map (fun x => (g * x) % p), paleyClique_scale_qnr_to_sqDiffFree hp hg_qnr hWclq,
           by rw [List.length_map, hWlen]⟩
  · intro A hA
    have hcl := sqDiffFree_scale_qnr_to_clique hp hodd hg_qnr hA
    have hle := hclique_ub _ hcl
    rwa [List.length_map] at hle

/-- **MASTER SOUNDNESS THEOREM FOR SINGLE-CALL `checkPaleyS3Cert`:** -/
theorem exact_paley_of_s3_cert {p g m : Nat} {Wclq : List Nat} {inv : List Nat}
    {certs : List (Nat × CliqueRefuteTree)}
    (h : checkPaleyS3Cert p g m Wclq inv certs = true) :
    ((IsPaleyClique p Wclq ∧ Wclq.length = m) ∧ (∀ K : List Nat, IsPaleyClique p K → K.length ≤ m)) ∧
    ((∃ W : List Nat, IsSqDiffFree p W ∧ W.length = m) ∧ (∀ A : List Nat, IsSqDiffFree p A → A.length ≤ m)) := by
  unfold checkPaleyS3Cert at h; dsimp only at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine exact_paley_of_s3_orbits h.1 (fun c hc => ?_)
  have h1 := h.2 c hc
  cases hf : certs.find? (fun pr => pr.1 == c) with
  | none => rw [hf] at h1; exact Bool.noConfusion h1
  | some pr => rw [hf] at h1; exact ⟨pr.2, h1⟩

/-! ### Section 6: O(1) GMP Bit-Packed Fast Verifier (Zero `maxRecDepth`, 100× Kernel Speedup) -/

/-- Structurally recursive binary range checker on `[lo, lo + 2^d)` (depth `d ≤ 10`, instant kernel `decide`). -/
def allRangePow (f : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => f lo
  | d + 1, lo => allRangePow f d lo && allRangePow f d (lo + (1 <<< d))

theorem allRangePow_sound (f : Nat → Bool) :
    ∀ (d lo : Nat), allRangePow f d lo = true →
      ∀ x : Nat, lo ≤ x → x < lo + 2 ^ d → f x = true
  | 0, lo, h, x, h1, h2 => by
      have hx : x = lo := by omega
      subst hx; exact h
  | d + 1, lo, h, x, h1, h2 => by
      simp only [allRangePow, Bool.and_eq_true, Nat.shiftLeft_eq, Nat.one_mul] at h
      rw [Nat.pow_succ] at h2
      by_cases hx : x < lo + 2 ^ d
      · exact allRangePow_sound f d lo h.1 x h1 hx
      · exact allRangePow_sound f d (lo + 2 ^ d) h.2 x (by omega) (by omega)

/-- Binary divide-and-conquer primality check for `p ≤ 1024` (structural depth `10`, instant `decide`). -/
def isPrimeFast (p : Nat) : Bool :=
  decide (2 ≤ p) && decide (p ≤ 1024) &&
  allRangePow (fun d => if d < 2 || p ≤ d then true else p % d != 0) 10 0

theorem isPrimeNat_of_fast {p : Nat} (h : isPrimeFast p = true) : IsPrimeNat p := by
  unfold isPrimeFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, fun d hdvd => ?_⟩
  have hd_pos : 0 < d := by rcases hdvd with ⟨k, hk⟩; cases d with | zero => simp at hk; omega | succ _ => omega
  have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hdvd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases hp' : d = p
    · exact Or.inr hp'
    · exfalso
      have hnd := allRangePow_sound _ 10 0 h.2 d (Nat.zero_le _) (by have := h.1.2; omega)
      have hcond : (decide (d < 2) || decide (p ≤ d)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hnd
      exact hnd (Nat.mod_eq_zero_of_dvd hdvd)

/-- Structurally recursive binary OR over `k ∈ [lo, lo + 2^d)` with `k < hi` of `1 <<< (((k+1)^2) % p)`. -/
def qrBitsPow (p hi : Nat) : Nat → Nat → Nat
  | 0, k => if k < hi then 1 <<< (((k + 1) * (k + 1)) % p) else 0
  | d + 1, k => qrBitsPow p hi d k ||| qrBitsPow p hi d (k + (1 <<< d))

private theorem testBit_qrBitsPow_iff (p hi r : Nat) :
    ∀ (d lo : Nat),
      Nat.testBit (qrBitsPow p hi d lo) r = true ↔
        ∃ k : Nat, lo ≤ k ∧ k < lo + 2 ^ d ∧ k < hi ∧ ((k + 1) * (k + 1)) % p = r
  | 0, lo => by
      unfold qrBitsPow
      by_cases hlt : lo < hi
      · simp only [hlt, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
        constructor
        · intro heq; exact ⟨lo, Nat.le_refl _, by omega, hlt, heq⟩
        · rintro ⟨k, h1, h2, _, heq⟩
          have hk : k = lo := by omega
          subst hk
          exact heq
      · simp only [hlt, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro k h1 h2 h3
        have hk : k = lo := by omega
        subst hk
        exact absurd h3 hlt
  | d + 1, lo => by
      simp only [qrBitsPow, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_or, Bool.or_eq_true,
                 testBit_qrBitsPow_iff p hi r d lo, testBit_qrBitsPow_iff p hi r d (lo + 2 ^ d), Nat.pow_succ]
      constructor
      · rintro (⟨k, h1, h2, h3, h4⟩ | ⟨k, h1, h2, h3, h4⟩)
        · exact ⟨k, h1, by omega, h3, h4⟩
        · exact ⟨k, by omega, by omega, h3, h4⟩
      · rintro ⟨k, h1, h2, h3, h4⟩
        by_cases hk : k < lo + 2 ^ d
        · exact Or.inl ⟨k, h1, hk, h3, h4⟩
        · exact Or.inr ⟨k, by omega, by omega, h3, h4⟩

def qrBitsFast (p : Nat) : Nat := qrBitsPow p ((p - 1) / 2) 10 0

theorem qrBitsFast_eq_qrBits {p : Nat} (hp : p ≤ 1024) : qrBitsFast p = qrBits p := by
  apply Nat.eq_of_testBit_eq; intro r
  apply Bool.eq_iff_iff.mpr
  unfold qrBitsFast qrBits
  rw [testBit_qrBitsPow_iff, testBit_listToBitmask]
  unfold qrList
  rw [List.mem_map]
  constructor
  · rintro ⟨k, _, _, hk3, heq⟩; exact ⟨k, List.mem_range.mpr hk3, heq⟩
  · rintro ⟨k, hk, heq⟩
    have hlt := List.mem_range.mp hk
    exact ⟨k, Nat.zero_le _, by omega, hlt, heq⟩

/-- O(1) GMP 10-bit-per-entry modular inverse lookup (`p < 1024`). -/
def invBitsGet (invBits r : Nat) : Nat := (invBits >>> (10 * r)) &&& 1023

/-- Structural depth-10 modular inverse table verification (`checkInvBits`, `p ≤ 1024`). -/
def checkInvBits (p invBits : Nat) : Bool :=
  decide (p ≤ 1024) &&
  allRangePow (fun r =>
    if r == 0 || p ≤ r then true
    else let ri := invBitsGet invBits r; decide (ri < p) && ((r * ri) % p == 1)) 10 0

/-- Materialized `List Nat` view of `invBits` (used ONLY in proofs, NEVER reduced by `decide`!). -/
def invListOfBits (p invBits : Nat) : List Nat :=
  (List.range p).map (invBitsGet invBits)

private theorem invGet_invListOfBits {p invBits r : Nat} (hr : r < p) :
    invGet (invListOfBits p invBits) r = invBitsGet invBits r := by
  unfold invGet invListOfBits
  have hlt : r < ((List.range p).map (invBitsGet invBits)).length := by
    rw [List.length_map, List.length_range]; exact hr
  rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map, List.getElem_range]

private theorem checkInvTable_of_bits {p invBits : Nat} (hok : checkInvBits p invBits = true) :
    checkInvTable p (invListOfBits p invBits) = true := by
  unfold checkInvBits at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  unfold checkInvTable
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨by unfold invListOfBits; rw [List.length_map, List.length_range], fun k hk => ?_⟩
  have h := allRangePow_sound _ 10 0 hok.2 (k + 1) (Nat.zero_le _) (by have := hok.1; omega)
  have hcond : ((k + 1 == 0) || decide (p ≤ k + 1)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hlt : k + 1 < p := by omega
  have heq : (invListOfBits p invBits)[k + 1]?.getD 0 = invBitsGet invBits (k + 1) :=
    invGet_invListOfBits hlt
  rw [heq]; exact h

/-- Fast `S₃` orbit-minimum using O(1) GMP `invBitsGet` (matches `orbMin` identically!). -/
def orbMinBits (p invBits c : Nat) : Nat :=
  let o1 := c
  let o2 := (p + 1 - c) % p
  let o3 := invBitsGet invBits c
  let o4 := invBitsGet invBits ((p + 1 - c) % p)
  let o5 := ((c + p - 1) * invBitsGet invBits c) % p
  let o6 := (c * invBitsGet invBits ((c + p - 1) % p)) % p
  min o1 (min o2 (min o3 (min o4 (min o5 o6))))

private theorem orbMinBits_eq_orbMin {p invBits c : Nat} (hc : c < p) :
    orbMinBits p invBits c = orbMin p (invListOfBits p invBits) c := by
  have hp_pos : 0 < p := by omega
  unfold orbMinBits orbMin
  rw [invGet_invListOfBits hc,
      invGet_invListOfBits (Nat.mod_lt (p + 1 - c) hp_pos),
      invGet_invListOfBits (Nat.mod_lt (c + p - 1) hp_pos)]

/-- Structurally recursive binary filter over `[lo, lo + 2^d)` (depth `10`, instant `decide`). -/
def filterRangePow (f : Nat → Bool) : Nat → Nat → List Nat
  | 0, lo => if f lo then [lo] else []
  | d + 1, lo => filterRangePow f d lo ++ filterRangePow f d (lo + (1 <<< d))

private theorem mem_filterRangePow_iff (f : Nat → Bool) :
    ∀ (d lo x : Nat), x ∈ filterRangePow f d lo ↔ (lo ≤ x ∧ x < lo + 2 ^ d ∧ f x = true)
  | 0, lo, x => by
      unfold filterRangePow
      cases hf : f lo
      · simp only [Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
        rintro ⟨h1, h2, h3⟩; have hx : x = lo := by omega
        subst hx; rw [hf] at h3; exact Bool.noConfusion h3
      · simp only [↓reduceIte, List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨Nat.le_refl _, by omega, hf⟩
        · rintro ⟨h1, h2, _⟩; omega
  | d + 1, lo, x => by
      simp only [filterRangePow, Nat.shiftLeft_eq, Nat.one_mul, List.mem_append,
                 mem_filterRangePow_iff f d lo x, mem_filterRangePow_iff f d (lo + 2 ^ d) x, Nat.pow_succ]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, by omega, h3⟩
        · exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hx : x < lo + 2 ^ d
        · exact Or.inl ⟨h1, hx, h3⟩
        · exact Or.inr ⟨by omega, by omega, h3⟩

def candListFast (p qr : Nat) : List Nat :=
  filterRangePow (fun x => decide (x < p) && x != 0 && x != 1 && Nat.testBit qr x && Nat.testBit qr ((x + p - 1) % p)) 10 0

private theorem mem_candListFast_iff {p qr x : Nat} (hp : p ≤ 1024) :
    x ∈ candListFast p qr ↔ x ∈ candList p qr := by
  unfold candListFast candList
  rw [mem_filterRangePow_iff, List.mem_filter, List.mem_range]
  simp only [Nat.zero_le, Nat.zero_add, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩; exact ⟨h1, ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩⟩
  · rintro ⟨h1, ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩⟩; exact ⟨by omega, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩

def orbitSubFast (p qr invBits : Nat) (cand : List Nat) (c : Nat) : List Nat :=
  cand.filter (fun d => d != c && Nat.testBit qr ((d + p - c) % p) && decide (c ≤ orbMinBits p invBits d))

/-- Pack adjacency matrix of `sub` into ONE single GMP `Nat` (`stride = sub.length` bits per row). -/
def adjBitsOfSub (p qr : Nat) (sub : List Nat) : Nat :=
  let stride := sub.length
  let rec goRows (i : Nat) : List Nat → Nat
    | [] => 0
    | a :: rest =>
        let row := adjListOfSub.go p qr a 0 sub
        (row <<< (i * stride)) ||| goRows (i + 1) rest
  goRows 0 sub

/-- O(1) GMP row extraction `(adjBits >>> (v * stride)) &&& maskAll`. -/
def adjRowBits (adjBits stride maskAll v : Nat) : Nat :=
  (adjBits >>> (v * stride)) &&& maskAll

private theorem adjListOfSub_go_lt (p qr a : Nat) :
    ∀ (j : Nat) (bs : List Nat) (pos : Nat), j + bs.length ≤ pos →
      Nat.testBit (adjListOfSub.go p qr a j bs) pos = false
  | _, [], _, _ => Nat.zero_testBit _
  | j, b :: bs, pos, hge => by
      simp only [adjListOfSub.go]
      have hrec := adjListOfSub_go_lt p qr a (j + 1) bs pos (by simp at hge; omega)
      split
      · rw [Nat.testBit_or, hrec, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        have hne : j ≠ pos := by simp at hge; omega
        simp [hne]
      · exact hrec

private theorem adjBitsOfSub_goRows_testBit (p qr : Nat) (sub : List Nat) :
    ∀ (i : Nat) (rows : List Nat) (idx j : Nat) (hlt : idx < rows.length) (_hj : j < sub.length),
      Nat.testBit (adjBitsOfSub.goRows p qr sub sub.length i rows) ((i + idx) * sub.length + j) =
      Nat.testBit (adjListOfSub.go p qr (rows[idx]'hlt) 0 sub) j := by
  have hshift_zero : ∀ (k : Nat) (L : List Nat) (pos : Nat), pos < k * sub.length →
      Nat.testBit (adjBitsOfSub.goRows p qr sub sub.length k L) pos = false := by
    intro k L
    induction L generalizing k with
    | nil => intro pos _; exact Nat.zero_testBit pos
    | cons a rest ih =>
      intro pos hpos
      simp only [adjBitsOfSub.goRows]
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have h1 : ¬ k * sub.length ≤ pos := by omega
      have h2 := ih (k + 1) pos (by rw [Nat.add_mul, Nat.one_mul]; omega)
      simp [h1, h2]
  intro i rows
  induction rows generalizing i with
  | nil => intro _ _ hlt _; simp at hlt
  | cons a rest ih =>
    intro idx j hlt hj
    cases idx with
    | zero =>
      simp only [adjBitsOfSub.goRows, Nat.add_zero, List.getElem_cons_zero]
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : i * sub.length ≤ i * sub.length + j := by omega
      have hsub : i * sub.length + j - i * sub.length = j := by omega
      have hrest : Nat.testBit (adjBitsOfSub.goRows p qr sub sub.length (i + 1) rest) (i * sub.length + j) = false :=
        hshift_zero (i + 1) rest _ (by rw [Nat.add_mul, Nat.one_mul]; omega)
      simp only [hge, decide_true, hsub, Bool.true_and, hrest, Bool.or_false]
    | succ idx' =>
      simp only [adjBitsOfSub.goRows, List.getElem_cons_succ]
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge_row : i * sub.length ≤ (i + (idx' + 1)) * sub.length + j := by
        have : i ≤ i + (idx' + 1) := by omega
        have := Nat.mul_le_mul_right sub.length this; omega
      have hdiff_ge : sub.length ≤ (i + (idx' + 1)) * sub.length + j - i * sub.length := by
        have : (i + 1) * sub.length ≤ (i + (idx' + 1)) * sub.length :=
          Nat.mul_le_mul_right sub.length (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hhead : Nat.testBit (adjListOfSub.go p qr a 0 sub) ((i + (idx' + 1)) * sub.length + j - i * sub.length) = false :=
        adjListOfSub_go_lt p qr a 0 sub _ (by omega)
      have htail := ih (i + 1) idx' j (by simp at hlt; omega) hj
      rw [show i + 1 + idx' = i + (idx' + 1) by omega] at htail
      simp only [hge_row, decide_true, Bool.true_and, hhead, Bool.false_or, htail]

/-- Ultra-fast balanced certificate tree (`cut` compresses depth-60 branch spines to `log₂(60) = 6`!). -/
inductive FastCliqueTree
  | empty
  | col (classes : List (List Nat))
  | br (v : Nat) (tIn tOut : FastCliqueTree)
  | cut (halfMask : Nat) (tLeft tRight : FastCliqueTree)

def maskOfVerts : List Nat → Nat
  | [] => 0
  | v :: vs => (1 <<< v) ||| maskOfVerts vs

def unionVerts : List (List Nat) → Nat
  | [] => 0
  | vs :: rest => maskOfVerts vs ||| unionVerts rest

def isIndepVerts (adjBits stride maskAll : Nat) (vs : List Nat) : Bool :=
  let m := maskOfVerts vs
  vs.all (fun v => (m &&& adjRowBits adjBits stride maskAll v) == 0)

def verifyTreeFast (adjBits stride maskAll : Nat) : Nat → Nat → Nat → FastCliqueTree → Bool
  | _, _, mustHit, .empty => mustHit == 0
  | k, mask, _, .col classes =>
      decide (classes.length < k) &&
      ((mask &&& unionVerts classes) == mask) &&
      classes.all (isIndepVerts adjBits stride maskAll)
  | k, mask, mustHit, .br v tIn tOut =>
      let mIn := mask &&& adjRowBits adjBits stride maskAll v
      let mOut := mask &&& (mask ^^^ (1 <<< v))
      let mustOut := mustHit &&& (mustHit ^^^ (1 <<< v))
      decide (2 ≤ k) &&
      verifyTreeFast adjBits stride maskAll (k - 1) mIn mIn tIn &&
      verifyTreeFast adjBits stride maskAll k mOut mustOut tOut
  | k, mask, mustHit, .cut halfMask tLeft tRight =>
      let L := mustHit &&& halfMask
      let R := mustHit &&& (mustHit ^^^ halfMask)
      let mRight := mask &&& (mask ^^^ (mask &&& L))
      verifyTreeFast adjBits stride maskAll k mask L tLeft &&
      verifyTreeFast adjBits stride maskAll k mRight R tRight

private theorem mem_of_testBit_maskOfVerts :
    ∀ (vs : List Nat) (x : Nat), Nat.testBit (maskOfVerts vs) x = true → x ∈ vs
  | [], x, h => by simp [maskOfVerts] at h
  | v :: vs, x, h => by
      simp only [maskOfVerts, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul,
                 Nat.testBit_two_pow, decide_eq_true_eq] at h
      rcases h with rfl | hrest
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem v (mem_of_testBit_maskOfVerts vs x hrest)

private theorem isIndepVerts_at_most_one {adjBits stride maskAll : Nat} {vs : List Nat}
    (hind : isIndepVerts adjBits stride maskAll vs = true)
    {K : List Nat}
    (hadj : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → Nat.testBit (adjRowBits adjBits stride maskAll x) y = true) :
    ∀ x ∈ K, ∀ y ∈ K, Nat.testBit (maskOfVerts vs) x = true → Nat.testBit (maskOfVerts vs) y = true → x = y := by
  intro x hx y hy hbx hby
  by_cases hxy : x = y
  · exact hxy
  · exfalso
    unfold isIndepVerts at hind; dsimp only at hind
    rw [List.all_eq_true] at hind
    have hxvs : x ∈ vs := mem_of_testBit_maskOfVerts vs x hbx
    have hzero := beq_iff_eq.mp (hind x hxvs)
    have htb : Nat.testBit (maskOfVerts vs &&& adjRowBits adjBits stride maskAll x) y = false := by
      rw [hzero]; exact Nat.zero_testBit y
    rw [Nat.testBit_and, hby, hadj x hx y hy hxy] at htb
    exact Bool.noConfusion htb

private theorem coloringFast_refutes_clique {adjBits stride maskAll : Nat} :
    ∀ (classes : List (List Nat)) (k mask : Nat),
      classes.length < k →
      (mask &&& unionVerts classes) = mask →
      classes.all (isIndepVerts adjBits stride maskAll) = true →
      ∀ K : List Nat, K.Nodup → k ≤ K.length →
        (∀ x ∈ K, Nat.testBit mask x = true) →
        (∀ x ∈ K, ∀ y ∈ K, x ≠ y → Nat.testBit (adjRowBits adjBits stride maskAll x) y = true) →
        False
  | [], k, mask, hlen, hcov, _, K, _, hKlen, hKmask, _ => by
      simp only [unionVerts, Nat.and_zero] at hcov
      cases K with
      | nil => simp at hlen hKlen; omega
      | cons x _ =>
        have hx := hKmask x (List.mem_cons_self ..)
        rw [← hcov] at hx; simp at hx
  | vs :: rest, k, mask, hlen, hcov, hall, K, hKnd, hKlen, hKmask, hKadj => by
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have hcl_lt : rest.length < k - 1 := by simp at hlen; omega
      let restMask := mask &&& unionVerts rest
      have hrest_cov : (restMask &&& unionVerts rest) = restMask := by
        dsimp only [restMask]; rw [Nat.and_assoc, Nat.and_self]
      by_cases hex : ∃ x ∈ K, Nat.testBit (maskOfVerts vs) x = true
      · obtain ⟨x0, hx0K, hx0c⟩ := hex
        let K' := K.erase x0
        have hK'nd : K'.Nodup := List.Nodup.erase x0 hKnd
        have hK'len : k - 1 ≤ K'.length := by
          dsimp only [K']; have := List.length_erase_of_mem hx0K; omega
        have hK'adj : ∀ y ∈ K', ∀ z ∈ K', y ≠ z → Nat.testBit (adjRowBits adjBits stride maskAll y) z = true :=
          fun y hy z hz hyz => hKadj y (List.mem_of_mem_erase hy) z (List.mem_of_mem_erase hz) hyz
        have hK'mask : ∀ y ∈ K', Nat.testBit restMask y = true := by
          intro y hy
          have hyK := List.mem_of_mem_erase hy
          have hyne : y ≠ x0 := ne_of_mem_erase_nodup hKnd hy
          have hym := hKmask y hyK
          have hyu := testBit_mask_union hcov hym
          simp only [unionVerts, Nat.testBit_or, Bool.or_eq_true] at hyu
          have hy_not_c : Nat.testBit (maskOfVerts vs) y ≠ true := fun hyc =>
            hyne (isIndepVerts_at_most_one hall.1 hKadj y hyK x0 hx0K hyc hx0c)
          have hy_rest : Nat.testBit (unionVerts rest) y = true := by
            rcases hyu with h1 | h2
            · exact absurd h1 hy_not_c
            · exact h2
          dsimp only [restMask]; rw [Nat.testBit_and, hym, hy_rest]; rfl
        exact coloringFast_refutes_clique rest (k - 1) restMask hcl_lt hrest_cov hall.2
          K' hK'nd hK'len hK'mask hK'adj
      · have hK'mask : ∀ y ∈ K, Nat.testBit restMask y = true := by
          intro y hy
          have hym := hKmask y hy
          have hyu := testBit_mask_union hcov hym
          simp only [unionVerts, Nat.testBit_or, Bool.or_eq_true] at hyu
          have hy_rest : Nat.testBit (unionVerts rest) y = true := by
            rcases hyu with h1 | h2
            · exact absurd ⟨y, hy, h1⟩ hex
            · exact h2
          dsimp only [restMask]; rw [Nat.testBit_and, hym, hy_rest]; rfl
        exact coloringFast_refutes_clique rest (k - 1) restMask hcl_lt hrest_cov hall.2
          K hKnd (by omega) hK'mask hKadj

theorem verifyTreeFast_sound {adjBits stride maskAll : Nat} :
    ∀ (t : FastCliqueTree) (k mask mustHit : Nat),
      verifyTreeFast adjBits stride maskAll k mask mustHit t = true →
      ∀ K : List Nat, K.Nodup → k ≤ K.length →
        (∀ x ∈ K, Nat.testBit mask x = true) →
        (∃ x0 ∈ K, Nat.testBit mustHit x0 = true) →
        (∀ x ∈ K, ∀ y ∈ K, x ≠ y → Nat.testBit (adjRowBits adjBits stride maskAll x) y = true) →
        False
  | .empty, _, _, mustHit, hv, _, _, _, _, ⟨x0, _, hx0⟩, _ => by
      simp only [verifyTreeFast, beq_iff_eq] at hv
      rw [hv, Nat.zero_testBit] at hx0
      exact Bool.noConfusion hx0
  | .col classes, k, mask, _, hv, K, hnd, hlen, hmask, _, hadj => by
      simp only [verifyTreeFast, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
      exact coloringFast_refutes_clique classes k mask hv.1.1 hv.1.2 hv.2 K hnd hlen hmask hadj
  | .br v tIn tOut, k, mask, mustHit, hv, K, hnd, hlen, hmask, ⟨x0, hx0K, hx0m⟩, hadj => by
      simp only [verifyTreeFast, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hk2 : 2 ≤ k := hv.1.1
      by_cases hvK : v ∈ K
      · let K' := K.erase v
        have hK'nd : K'.Nodup := List.Nodup.erase v hnd
        have hK'len : k - 1 ≤ K'.length := by dsimp only [K']; have := List.length_erase_of_mem hvK; omega
        have hK'adj : ∀ x ∈ K', ∀ y ∈ K', x ≠ y → Nat.testBit (adjRowBits adjBits stride maskAll x) y = true :=
          fun x hx y hy hxy => hadj x (List.mem_of_mem_erase hx) y (List.mem_of_mem_erase hy) hxy
        have hK'mask : ∀ x ∈ K', Nat.testBit (mask &&& adjRowBits adjBits stride maskAll v) x = true := by
          intro x hx
          have hxK := List.mem_of_mem_erase hx
          have hxne := ne_of_mem_erase_nodup hnd hx
          rw [Nat.testBit_and, hmask x hxK, hadj v hvK x hxK hxne.symm]; rfl
        cases hK'eq : K' with
        | nil => rw [hK'eq] at hK'len; simp at hK'len; omega
        | cons y _ =>
          have hyK' : y ∈ K' := by rw [hK'eq]; exact List.mem_cons_self ..
          exact verifyTreeFast_sound tIn (k - 1) (mask &&& adjRowBits adjBits stride maskAll v)
            (mask &&& adjRowBits adjBits stride maskAll v) hv.1.2
            K' hK'nd hK'len hK'mask ⟨y, hyK', hK'mask y hyK'⟩ hK'adj
      · have hKmask' : ∀ x ∈ K, Nat.testBit (mask &&& (mask ^^^ (1 <<< v))) x = true := by
          intro x hx
          have hxne : x ≠ v := fun h => hvK (h ▸ hx)
          have hxm := hmask x hx
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, hxm]
          have hne' : v ≠ x := hxne.symm
          simp [hne']
        have hx0_ne : x0 ≠ v := fun h => hvK (h ▸ hx0K)
        have hx0_must' : Nat.testBit (mustHit &&& (mustHit ^^^ (1 <<< v))) x0 = true := by
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, hx0m]
          have hne' : v ≠ x0 := hx0_ne.symm
          simp [hne']
        exact verifyTreeFast_sound tOut k (mask &&& (mask ^^^ (1 <<< v)))
          (mustHit &&& (mustHit ^^^ (1 <<< v))) hv.2 K hnd hlen hKmask' ⟨x0, hx0K, hx0_must'⟩ hadj
  | .cut halfMask tLeft tRight, k, mask, mustHit, hv, K, hnd, hlen, hmask, ⟨x0, hx0K, hx0m⟩, hadj => by
      simp only [verifyTreeFast, Bool.and_eq_true] at hv
      by_cases hexL : ∃ x ∈ K, Nat.testBit (mustHit &&& halfMask) x = true
      · exact verifyTreeFast_sound tLeft k mask (mustHit &&& halfMask) hv.1 K hnd hlen hmask hexL hadj
      · have hKmaskR : ∀ x ∈ K, Nat.testBit (mask &&& (mask ^^^ (mask &&& (mustHit &&& halfMask)))) x = true := by
          intro x hx
          have hxm := hmask x hx
          have hxL : Nat.testBit (mustHit &&& halfMask) x = false := by
            cases hb : Nat.testBit (mustHit &&& halfMask) x
            · rfl
            · exact absurd ⟨x, hx, hb⟩ hexL
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hxm, hxL]; rfl
        have hx0L : Nat.testBit (mustHit &&& halfMask) x0 = false := by
          cases hb : Nat.testBit (mustHit &&& halfMask) x0
          · rfl
          · exact absurd ⟨x0, hx0K, hb⟩ hexL
        rw [Nat.testBit_and, hx0m, Bool.true_and] at hx0L
        have hx0R : Nat.testBit (mustHit &&& (mustHit ^^^ halfMask)) x0 = true := by
          rw [Nat.testBit_and, Nat.testBit_xor, hx0m, hx0L]; rfl
        exact verifyTreeFast_sound tRight k (mask &&& (mask ^^^ (mask &&& (mustHit &&& halfMask))))
          (mustHit &&& (mustHit ^^^ halfMask)) hv.2 K hnd hlen hKmaskR ⟨x0, hx0K, hx0R⟩ hadj

/-- Fast O(log p) prefix checker using `isPrimeFast`, precomputed `qr`, and `checkInvBits`. -/
def checkPaleyPrefixFast (p g m invBits qr : Nat) (Wclq : List Nat) : Bool :=
  isPrimeFast p && (p % 4 == 1) && (3 ≤ m) &&
  (0 < g) && (g < p) && !Nat.testBit qr g &&
  Wclq.Nodup && Wclq.all (fun a => a < p) && (Wclq.length == m) &&
  Wclq.all (fun a => Wclq.all (fun b => if a == b then true else Nat.testBit qr ((a + p - b) % p))) &&
  checkInvBits p invBits

/-- Ultra-fast single-orbit checker using precomputed `qr`, `cand`, O(1) GMP `invBits`, and `adjBitsOfSub`. -/
def checkPaleyOrbitFast (p m invBits qr : Nat) (cand : List Nat) (c : Nat) (t : FastCliqueTree) : Bool :=
  let sub := orbitSubFast p qr invBits cand c
  let stride := sub.length
  let maskAll := (1 <<< stride) - 1
  verifyTreeFast (adjBitsOfSub p qr sub) stride maskAll (m - 2) maskAll maskAll t

/-- **MASTER FAST SOUNDNESS THEOREM (`exact_paley_of_s3_fast`):**
    Establishes BOTH exact Paley clique number `ω(P_p) = m` AND exact Sárközy maximum `α(P_p) = m`
    using O(1) GMP bit-packed inverses, O(1) GMP adjacency rows, and zero `maxRecDepth`! -/
theorem exact_paley_of_s3_fast {p g m invBits qr : Nat} {Wclq cand : List Nat}
    (hqr : qr = qrBitsFast p)
    (hcand : cand = candListFast p qr)
    (hpre : checkPaleyPrefixFast p g m invBits qr Wclq = true)
    (horbits : ∀ c ∈ cand.filter (fun c => orbMinBits p invBits c == c),
      ∃ t : FastCliqueTree, checkPaleyOrbitFast p m invBits qr cand c t = true) :
    ((IsPaleyClique p Wclq ∧ Wclq.length = m) ∧ (∀ K : List Nat, IsPaleyClique p K → K.length ≤ m)) ∧
    ((∃ W : List Nat, IsSqDiffFree p W ∧ W.length = m) ∧ (∀ A : List Nat, IsSqDiffFree p A → A.length ≤ m)) := by
  unfold checkPaleyPrefixFast at hpre
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hpre
  have hp := isPrimeNat_of_fast hpre.1.1.1.1.1.1.1.1.1.1
  have hp1024 : p ≤ 1024 := by
    have hpf := hpre.1.1.1.1.1.1.1.1.1.1
    unfold isPrimeFast at hpf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpf
    exact hpf.1.2
  have hqr_eq : qr = qrBits p := by rw [hqr, qrBitsFast_eq_qrBits hp1024]
  have hp4 := hpre.1.1.1.1.1.1.1.1.1.2
  have hm3 := hpre.1.1.1.1.1.1.1.1.2
  have hg0 := hpre.1.1.1.1.1.1.1.2
  have hgp := hpre.1.1.1.1.1.1.2
  have hg_nqr := hpre.1.1.1.1.1.2
  have hWnd := hpre.1.1.1.1.2
  have hWlt := hpre.1.1.1.2
  have hWlen := hpre.1.1.2
  have hWadj := hpre.1.2
  have hinvBits := hpre.2
  have hodd : p % 2 = 1 := by omega
  have hp_pos : 0 < p := by have := hp.1; omega
  let inv := invListOfBits p invBits
  have hinv : checkInvTable p inv = true := checkInvTable_of_bits hinvBits
  have hg_qnr : IsQNR p g := by
    refine ⟨by rw [Nat.mod_eq_of_lt hgp]; omega, fun hsq => ?_⟩
    have ht := (testBit_qrBits_iff hp hodd hgp).mpr ⟨by rw [Nat.mod_eq_of_lt hgp]; omega, hsq⟩
    rw [← hqr_eq, hg_nqr] at ht; exact Bool.noConfusion ht
  have hWclq : IsPaleyClique p Wclq := by
    rw [List.all_eq_true] at hWlt hWadj
    refine ⟨hWnd, fun a ha => of_decide_eq_true (hWlt a ha), fun a ha b hb hab => ?_⟩
    have h1 := List.all_eq_true.mp (hWadj a ha) b hb
    simp only [hab, ↓reduceIte] at h1
    rw [hqr_eq] at h1
    exact (testBit_qrBits_iff hp hodd (Nat.mod_lt _ hp_pos)).mp h1
  -- Core Paley clique upper bound via S₃ orbit-min + verifyTreeFast_sound!
  have hclique_ub : ∀ K : List Nat, IsPaleyClique p K → K.length ≤ m := by
    intro K hK
    by_cases hle : K.length ≤ m
    · exact hle
    · exfalso
      have hKge3 : 3 ≤ K.length := by omega
      let ratios := K.flatMap fun a => K.flatMap fun b => K.flatMap fun c =>
        if a ≠ b ∧ a ≠ c ∧ b ≠ c then [affineRatio p inv a b c] else []
      have hratios_ne : ratios ≠ [] := by
        cases K with
        | nil => simp at hKge3
        | cons a0 r1 =>
          cases r1 with
          | nil => simp at hKge3
          | cons a1 r2 =>
            cases r2 with
            | nil => simp at hKge3
            | cons a2 _ =>
              have hnd := hK.1
              rw [List.nodup_cons, List.nodup_cons] at hnd
              have h01 : a0 ≠ a1 := fun h => hnd.1 (h ▸ List.mem_cons_self ..)
              have h02 : a0 ≠ a2 := fun h => hnd.1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have h12 : a1 ≠ a2 := fun h => hnd.2.1 (h ▸ List.mem_cons_self ..)
              intro heq
              have hmem : affineRatio p inv a0 a1 a2 ∈ ratios := by
                dsimp only [ratios]
                rw [List.mem_flatMap]; refine ⟨a0, List.mem_cons_self .., ?_⟩
                rw [List.mem_flatMap]; refine ⟨a1, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
                rw [List.mem_flatMap]; refine ⟨a2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), ?_⟩
                simp [h01, h02, h12]
              rw [heq] at hmem; cases hmem
      let mstar := listMin ratios
      have hmstar_mem : mstar ∈ ratios := listMin_mem hratios_ne
      dsimp only [ratios] at hmstar_mem
      rw [List.mem_flatMap] at hmstar_mem; obtain ⟨a0, ha0K, hm1⟩ := hmstar_mem
      rw [List.mem_flatMap] at hm1; obtain ⟨b0, hb0K, hm2⟩ := hm1
      rw [List.mem_flatMap] at hm2; obtain ⟨c0, hc0K, hm3⟩ := hm2
      have hdist : a0 ≠ b0 ∧ a0 ≠ c0 ∧ b0 ≠ c0 := by
        by_cases h : a0 ≠ b0 ∧ a0 ≠ c0 ∧ b0 ≠ c0
        · exact h
        · simp [h] at hm3
      have hm3' : mstar = affineRatio p inv a0 b0 c0 := by
        simp only [hdist.1, hdist.2.1, hdist.2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, List.mem_singleton] at hm3
        exact hm3
      have ha0lt := hK.2.1 a0 ha0K; have hb0lt := hK.2.1 b0 hb0K; have hc0lt := hK.2.1 c0 hc0K
      let d0 := (b0 + p - a0) % p
      have hd0_qr : IsQR p d0 := hK.2.2 b0 hb0K a0 ha0K hdist.1.symm
      have hd0_pos : 1 ≤ d0 ∧ d0 < p := by
        have hlt := Nat.mod_lt (b0 + p - a0) hp_pos
        have hne := hd0_qr.1; rw [Nat.mod_eq_of_lt hlt] at hne; omega
      have hs_spec := checkInvTable_spec hinv hd0_pos.1 hd0_pos.2
      let s := invGet inv d0
      have hs_qr : IsQR p s := inv_qr_is_qr hp hd0_qr hs_spec.2
      let φ : Nat → Nat := fun x => (s * ((x + (p - a0)) % p)) % p
      let K' := K.map φ
      have hK' : IsPaleyClique p K' := paleyClique_affine hp ha0lt hs_qr hK
      have hphi_a0 : φ a0 = 0 := by
        dsimp only [φ]; rw [Nat.add_sub_of_le (by omega : a0 ≤ p), Nat.mod_self, Nat.mul_zero, Nat.zero_mod]
      have hphi_b0 : φ b0 = 1 := by
        dsimp only [φ]
        have hba : (b0 + (p - a0)) % p = d0 := by dsimp only [d0]; congr 1; omega
        rw [hba, Nat.mul_comm]; exact hs_spec.2
      have hphi_c0 : φ c0 = mstar := by
        rw [hm3']; unfold affineRatio; dsimp only [φ, s, d0]
        rw [show c0 + (p - a0) = c0 + p - a0 by omega, Nat.mul_comm]
      have h0K' : 0 ∈ K' := List.mem_map.mpr ⟨a0, ha0K, hphi_a0⟩
      have h1K' : 1 ∈ K' := List.mem_map.mpr ⟨b0, hb0K, hphi_b0⟩
      have hmK' : mstar ∈ K' := List.mem_map.mpr ⟨c0, hc0K, hphi_c0⟩
      have hK'ratios : ∀ x ∈ K', ∀ y ∈ K', ∀ z ∈ K', x ≠ y → x ≠ z → y ≠ z →
          mstar ≤ affineRatio p inv x y z := by
        intro x hx y hy z hz hxy hxz hyz
        rcases List.mem_map.mp hx with ⟨u, huK, rfl⟩
        rcases List.mem_map.mp hy with ⟨v, hvK, rfl⟩
        rcases List.mem_map.mp hz with ⟨w, hwK, rfl⟩
        have huv : u ≠ v := fun h => hxy (by rw [h])
        have huw : u ≠ w := fun h => hxz (by rw [h])
        have hvw : v ≠ w := fun h => hyz (by rw [h])
        rw [affineRatio_invariant hp hinv hs_qr.1 ha0lt (hK.2.1 u huK) (hK.2.1 v hvK) (hK.2.1 w hwK) huv]
        apply listMin_le
        dsimp only [ratios]
        rw [List.mem_flatMap]; refine ⟨u, huK, ?_⟩
        rw [List.mem_flatMap]; refine ⟨v, hvK, ?_⟩
        rw [List.mem_flatMap]; refine ⟨w, hwK, ?_⟩
        simp [huv, huw, hvw]
      have hphi_inj : ∀ x ∈ K, ∀ y ∈ K, φ x = φ y → x = y := fun x hx y hy hxy =>
        mod_add_cancel_right hp_pos (hK.2.1 x hx) (hK.2.1 y hy)
          (prime_mul_cancel_left hp hs_qr.1 (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos) hxy)
      have hm_ne0 : mstar ≠ 0 := fun h => hdist.2.1.symm (hphi_inj c0 hc0K a0 ha0K (by rw [hphi_c0, hphi_a0, h]))
      have hm_ne1 : mstar ≠ 1 := fun h => hdist.2.2.symm (hphi_inj c0 hc0K b0 hb0K (by rw [hphi_c0, hphi_b0, h]))
      have hmlt : mstar < p := hK'.2.1 mstar hmK'
      have hm_cand : mstar ∈ cand := by
        rw [hcand, mem_candListFast_iff hp1024, hqr_eq]; unfold candList; rw [List.mem_filter]
        refine ⟨List.mem_range.mpr hmlt, ?_⟩
        have hqr0 : IsQR p mstar := by
          have := hK'.2.2 mstar hmK' 0 h0K' hm_ne0
          rwa [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hmlt] at this
        have hqr1 : IsQR p ((mstar + p - 1) % p) := hK'.2.2 mstar hmK' 1 h1K' hm_ne1
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
        exact ⟨⟨⟨hm_ne0, hm_ne1⟩, (testBit_qrBits_iff hp hodd hmlt).mpr hqr0⟩,
               (testBit_qrBits_iff hp hodd (Nat.mod_lt _ hp_pos)).mpr hqr1⟩
      have hm_orb : orbMinBits p invBits mstar = mstar := by
        rw [orbMinBits_eq_orbMin hmlt]
        have hge := orbMin_ge_of_all_six hp hinv (by omega) hmlt
          (hK'ratios 0 h0K' 1 h1K' mstar hmK' (by decide) hm_ne0.symm hm_ne1.symm)
          (hK'ratios 1 h1K' 0 h0K' mstar hmK' (by decide) hm_ne1.symm hm_ne0.symm)
          (hK'ratios 0 h0K' mstar hmK' 1 h1K' hm_ne0.symm (by decide) hm_ne1)
          (hK'ratios 1 h1K' mstar hmK' 0 h0K' hm_ne1.symm (by decide) hm_ne0)
          (hK'ratios mstar hmK' 0 h0K' 1 h1K' hm_ne0 hm_ne1 (by decide))
          (hK'ratios mstar hmK' 1 h1K' 0 h0K' hm_ne1 hm_ne0 (by decide))
        have hle' : orbMin p inv mstar ≤ mstar := Nat.min_le_left _ _
        dsimp only [inv] at hge hle'
        omega
      have hm_rep : mstar ∈ cand.filter (fun c => orbMinBits p invBits c == c) := by
        rw [List.mem_filter]; exact ⟨hm_cand, by simp [hm_orb]⟩
      obtain ⟨tcert, hcert⟩ := horbits mstar hm_rep
      unfold checkPaleyOrbitFast at hcert; dsimp only at hcert
      let sub := orbitSubFast p qr invBits cand mstar
      let B := ((K'.erase 0).erase 1).erase mstar
      have hB_nd : B.Nodup := List.Nodup.erase _ (List.Nodup.erase _ (List.Nodup.erase _ hK'.1))
      have hB_sub : ∀ d ∈ B, d ∈ sub := by
        intro d hd
        have hdm := ne_of_mem_erase_nodup (List.Nodup.erase _ (List.Nodup.erase _ hK'.1)) hd
        have hd1' := List.mem_of_mem_erase hd
        have hd1 := ne_of_mem_erase_nodup (List.Nodup.erase _ hK'.1) hd1'
        have hd0' := List.mem_of_mem_erase hd1'
        have hd0 := ne_of_mem_erase_nodup hK'.1 hd0'
        have hdK' := List.mem_of_mem_erase hd0'
        have hdlt := hK'.2.1 d hdK'
        have hd_cand : d ∈ cand := by
          rw [hcand, mem_candListFast_iff hp1024, hqr_eq]; unfold candList; rw [List.mem_filter]
          refine ⟨List.mem_range.mpr hdlt, ?_⟩
          have hqr0 : IsQR p d := by
            have := hK'.2.2 d hdK' 0 h0K' hd0
            rwa [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hdlt] at this
          have hqr1 : IsQR p ((d + p - 1) % p) := hK'.2.2 d hdK' 1 h1K' hd1
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
          exact ⟨⟨⟨hd0, hd1⟩, (testBit_qrBits_iff hp hodd hdlt).mpr hqr0⟩,
                 (testBit_qrBits_iff hp hodd (Nat.mod_lt _ hp_pos)).mpr hqr1⟩
        have hd_orb : mstar ≤ orbMinBits p invBits d := by
          rw [orbMinBits_eq_orbMin hdlt]
          exact orbMin_ge_of_all_six hp hinv (by omega) hdlt
            (hK'ratios 0 h0K' 1 h1K' d hdK' (by decide) hd0.symm hd1.symm)
            (hK'ratios 1 h1K' 0 h0K' d hdK' (by decide) hd1.symm hd0.symm)
            (hK'ratios 0 h0K' d hdK' 1 h1K' hd0.symm (by decide) hd1)
            (hK'ratios 1 h1K' d hdK' 0 h0K' hd1.symm (by decide) hd0)
            (hK'ratios d hdK' 0 h0K' 1 h1K' hd0 hd1 (by decide))
            (hK'ratios d hdK' 1 h1K' 0 h0K' hd1 hd0 (by decide))
        have hd_qrm : IsQR p ((d + p - mstar) % p) := hK'.2.2 d hdK' mstar hmK' hdm
        unfold sub orbitSubFast; rw [List.mem_filter]
        refine ⟨hd_cand, ?_⟩
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
        rw [hqr_eq]
        exact ⟨⟨hdm, (testBit_qrBits_iff hp hodd (Nat.mod_lt _ hp_pos)).mpr hd_qrm⟩, hd_orb⟩
      have hB_len : m - 2 ≤ B.length := by
        have h1er : 1 ∈ K'.erase 0 := (List.mem_erase_of_ne (by decide)).mpr h1K'
        have hmer : mstar ∈ (K'.erase 0).erase 1 :=
          (List.mem_erase_of_ne hm_ne1).mpr ((List.mem_erase_of_ne hm_ne0).mpr hmK')
        have hl0 := List.length_erase_of_mem h0K'
        have hl1 := List.length_erase_of_mem h1er
        have hl2 := List.length_erase_of_mem hmer
        have hlK' : K'.length = K.length := List.length_map ..
        dsimp only [B]; omega
      let idxB := B.map (fun d => indexOf d sub)
      have hidx_nd : idxB.Nodup := nodup_map_of_injOn hB_nd (fun x hx y hy hxy => by
        obtain ⟨_, hxeq⟩ := indexOf_spec (hB_sub x hx)
        obtain ⟨_, hyeq⟩ := indexOf_spec (hB_sub y hy)
        rw [← hxeq, ← hyeq]; simp [hxy])
      have hidx_len : m - 2 ≤ idxB.length := by rw [List.length_map]; exact hB_len
      have hidx_lt : ∀ i ∈ idxB, i < sub.length := fun i hi => by
        rcases List.mem_map.mp hi with ⟨d, hd, rfl⟩; exact (indexOf_spec (hB_sub d hd)).1
      have hidx_mask : ∀ i ∈ idxB, Nat.testBit ((1 <<< sub.length) - 1) i = true := fun i hi => by
        have hilt := hidx_lt i hi
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; simp [hilt]
      have hidx_adj : ∀ i ∈ idxB, ∀ j ∈ idxB, i ≠ j →
          Nat.testBit (adjRowBits (adjBitsOfSub p qr sub) sub.length ((1 <<< sub.length) - 1) i) j = true := by
        intro i hi j hj hij
        rcases List.mem_map.mp hi with ⟨x, hxB, rfl⟩
        rcases List.mem_map.mp hj with ⟨y, hyB, rfl⟩
        have hxy : x ≠ y := fun h => hij (by rw [h])
        obtain ⟨hxlt, hxeq⟩ := indexOf_spec (hB_sub x hxB)
        obtain ⟨hylt, hyeq⟩ := indexOf_spec (hB_sub y hyB)
        unfold adjRowBits
        rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul,
            Nat.testBit_two_pow_sub_one, decide_eq_true hylt, Bool.and_true]
        have hrow := adjBitsOfSub_goRows_testBit p qr sub 0 sub (indexOf x sub) (indexOf y sub) hxlt hylt
        rw [Nat.zero_add, hxeq] at hrow
        unfold adjBitsOfSub; rw [hrow]
        have htb := adjListOfSub_go_testBit p qr x 0 sub (indexOf y sub) hylt
        rw [Nat.zero_add, hyeq] at htb
        apply htb.mpr
        have hxK' := List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hxB))
        have hyK' := List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hyB))
        rw [hqr_eq]
        exact ⟨hxy, (testBit_qrBits_iff hp hodd (Nat.mod_lt _ hp_pos)).mpr (hK'.2.2 x hxK' y hyK' hxy)⟩
      have hidx_nonempty : ∃ x0 ∈ idxB, Nat.testBit ((1 <<< sub.length) - 1) x0 = true := by
        cases hidx_eq : idxB with
        | nil => rw [hidx_eq] at hidx_len; simp at hidx_len; omega
        | cons x0 _ =>
          have hx0 : x0 ∈ idxB := by rw [hidx_eq]; exact List.mem_cons_self ..
          exact ⟨x0, List.mem_cons_self .., hidx_mask x0 hx0⟩
      exact verifyTreeFast_sound tcert (m - 2) ((1 <<< sub.length) - 1) ((1 <<< sub.length) - 1) hcert
        idxB hidx_nd hidx_len hidx_mask hidx_nonempty hidx_adj
  refine ⟨⟨⟨hWclq, hWlen⟩, hclique_ub⟩, ?_, ?_⟩
  · exact ⟨Wclq.map (fun x => (g * x) % p), paleyClique_scale_qnr_to_sqDiffFree hp hg_qnr hWclq,
           by rw [List.length_map, hWlen]⟩
  · intro A hA
    have hcl := sqDiffFree_scale_qnr_to_clique hp hodd hg_qnr hA
    have hle := hclique_ub _ hcl
    rwa [List.length_map] at hle

end FrontierCrowns.PaleyCertCore
