-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import FrontierCrowns.Core

/-!
# Pillar 2: Universal Shifted Baumert Strong-Product Lift, Exact `O(1)` GCD-Aware
# Hit-Count Theorem, 100% All-Odd-Cycles (`N ≥ 17`) `D = 8` Shannon Capacity Closure,
# 14/14 Undefeated `3 (mod 4)` Ahmed Sweep (`C_31..C_83`), & 13 New Records (`C_87..C_135`)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, `autoImplicit = false`.
-/

namespace FrontierCrowns.ShannonAllOdd

open FrontierCrowns

/-! ### Section 1: Odd-Cycle Strong-Product Core & Monotonicity -/

/-- Two vertices `a, b ∈ ℤ/nℤ` are adjacent or equal in `C_n` iff their cyclic distance is `≤ 1`. -/
def CycleNear (n : Nat) (a b : Fin n) : Prop :=
  a.val = b.val ∨ (a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val

/-- An explicit independent set of size `M` in the `D`-fold strong product `C_n^{⊠D}`. -/
def HasCycleStrongPowIndep (n D M : Nat) : Prop :=
  ∃ enc : Fin M → (Fin D → Fin n),
    ∀ i j : Fin M, i ≠ j → ¬ (∀ t : Fin D, CycleNear n (enc i t) (enc j t))

theorem hasCycleStrongPowIndep_le {n D M1 M2 : Nat} (hle : M1 ≤ M2)
    (h : HasCycleStrongPowIndep n D M2) : HasCycleStrongPowIndep n D M1 := by
  obtain ⟨enc, hok⟩ := h
  refine ⟨fun i => enc (Fin.castLE hle i), fun i j hne => hok _ _ (fun heq => hne (Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val heq)))⟩

/-- Universal strong-product multiplication: `α(C_n^{⊠D₁}) ≥ M₁` and `α(C_n^{⊠D₂}) ≥ M₂`
    imply `α(C_n^{⊠(D₁+D₂)}) ≥ M₁ · M₂`. -/
theorem cycle_strong_pow_mul {n D1 D2 M1 M2 : Nat}
    (h1 : HasCycleStrongPowIndep n D1 M1) (h2 : HasCycleStrongPowIndep n D2 M2) :
    HasCycleStrongPowIndep n (D1 + D2) (M1 * M2) := by
  by_cases hM2 : M2 = 0
  · subst hM2; simp only [Nat.mul_zero]
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hM2_pos : 0 < M2 := by omega
  obtain ⟨enc1, hok1⟩ := h1
  obtain ⟨enc2, hok2⟩ := h2
  let enc : Fin (M1 * M2) → (Fin (D1 + D2) → Fin n) := fun k t =>
    if ht : t.val < D1 then
      enc1 ⟨k.val / M2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm M1 M2))⟩ ⟨t.val, ht⟩
    else
      enc2 ⟨k.val % M2, Nat.mod_lt _ hM2_pos⟩ ⟨t.val - D1, by have := t.isLt; omega⟩
  refine ⟨enc, fun i j hne hall => ?_⟩
  let i1 : Fin M1 := ⟨i.val / M2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm M1 M2))⟩
  let j1 : Fin M1 := ⟨j.val / M2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm M1 M2))⟩
  let i2 : Fin M2 := ⟨i.val % M2, Nat.mod_lt _ hM2_pos⟩
  let j2 : Fin M2 := ⟨j.val % M2, Nat.mod_lt _ hM2_pos⟩
  by_cases h1eq : i1 = j1
  · have h2ne : i2 ≠ j2 := by
      intro h2eq
      have hd : i.val / M2 = j.val / M2 := congrArg Fin.val h1eq
      have hm : i.val % M2 = j.val % M2 := congrArg Fin.val h2eq
      have hi := Nat.div_add_mod i.val M2; have hj := Nat.div_add_mod j.val M2
      rw [hd, hm] at hi
      exact hne (Fin.ext (by omega))
    apply hok2 i2 j2 h2ne
    intro t
    have h := hall ⟨D1 + t.val, by have := t.isLt; omega⟩
    dsimp only [enc] at h
    have hnot : ¬ (D1 + t.val < D1) := by omega
    simp only [hnot, ↓reduceDIte] at h
    have hsub : (⟨D1 + t.val - D1, by have := t.isLt; omega⟩ : Fin D2) = t := Fin.ext (by dsimp only; omega)
    rwa [hsub] at h
  · apply hok1 i1 j1 h1eq
    intro t
    have h := hall ⟨t.val, by have := t.isLt; omega⟩
    dsimp only [enc] at h
    simp only [t.isLt, ↓reduceDIte] at h
    exact h

/-! ### Section 2: Exact Dependent Indexing for Sums & Products (`finSumNat`, `finProdNat`) -/

/-- Exact finite product `∏_{i=0}^{n-1} f i` over `Nat`. -/
def finProdNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => finProdNat n (fun i => f i.castSucc) * f ⟨n, Nat.lt_succ_self n⟩

/-- Constructive injective decoder `Fin (∑_{i < M} w i) → Σ i : Fin M, Fin (w i)`. -/
def decodeFinSum : (M : Nat) → (w : Fin M → Nat) → Fin (finSumNat M w) → Σ i : Fin M, Fin (w i)
  | 0, _, idx => Fin.elim0 idx
  | M + 1, w, idx =>
      if h : idx.val < finSumNat M (fun i => w i.castSucc) then
        let p := decodeFinSum M (fun i => w i.castSucc) ⟨idx.val, h⟩
        ⟨p.1.castSucc, p.2⟩
      else
        ⟨⟨M, Nat.lt_succ_self M⟩,
         ⟨idx.val - finSumNat M (fun i => w i.castSucc), by
           have hlt : idx.val < finSumNat M (fun i => w i.castSucc) + w ⟨M, Nat.lt_succ_self M⟩ := idx.isLt
           omega⟩⟩

theorem decodeFinSum_inj : ∀ {M : Nat} {w : Fin M → Nat} {x y : Fin (finSumNat M w)},
    decodeFinSum M w x = decodeFinSum M w y → x = y
  | 0, _, x, _, _ => Fin.elim0 x
  | M + 1, w, x, y, hxy => by
      dsimp only [decodeFinSum] at hxy
      split at hxy <;> split at hxy
      · rename_i hx hy
        have h1 : (decodeFinSum M (fun i => w i.castSucc) ⟨x.val, hx⟩).1 =
            (decodeFinSum M (fun i => w i.castSucc) ⟨y.val, hy⟩).1 := by
          have := congrArg Sigma.fst hxy
          exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val this)
        have hEq : decodeFinSum M (fun i => w i.castSucc) ⟨x.val, hx⟩ =
            decodeFinSum M (fun i => w i.castSucc) ⟨y.val, hy⟩ := by
          cases px : decodeFinSum M (fun i => w i.castSucc) ⟨x.val, hx⟩ with
          | mk ix bx =>
            cases py : decodeFinSum M (fun i => w i.castSucc) ⟨y.val, hy⟩ with
            | mk iy by_ =>
              rw [px, py] at hxy h1
              subst h1
              have hval : bx.val = by_.val := by
                have := congrArg (fun p : Σ i : Fin (M + 1), Fin (w i) => p.2.val) hxy
                exact this
              congr 1; exact Fin.ext hval
        have := decodeFinSum_inj hEq
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · rename_i hx hy
        have hfst := congrArg (fun p : Σ i : Fin (M + 1), Fin (w i) => p.1.val) hxy
        dsimp only at hfst
        rw [Fin.val_castSucc] at hfst
        have := (decodeFinSum M (fun i => w i.castSucc) ⟨x.val, hx⟩).1.isLt
        omega
      · rename_i hx hy
        have hfst := congrArg (fun p : Σ i : Fin (M + 1), Fin (w i) => p.1.val) hxy
        dsimp only at hfst
        rw [Fin.val_castSucc] at hfst
        have := (decodeFinSum M (fun i => w i.castSucc) ⟨y.val, hy⟩).1.isLt
        omega
      · rename_i hx hy
        have hsnd := congrArg (fun p : Σ i : Fin (M + 1), Fin (w i) => p.2.val) hxy
        dsimp only at hsnd
        exact Fin.ext (by omega)

/-- Constructive injective decoder `Fin (∏_{t < D} f t) → (∀ t : Fin D, Fin (f t))`. -/
def decodeFinProd : (D : Nat) → (f : Fin D → Nat) → Fin (finProdNat D f) → (∀ t : Fin D, Fin (f t))
  | 0, _, _, t => Fin.elim0 t
  | D + 1, f, idx, t =>
      let b := f ⟨D, Nat.lt_succ_self D⟩
      have hb_pos : 0 < b := by
        cases hb : b with
        | zero =>
          have hlt : idx.val < finProdNat D (fun i => f i.castSucc) * b := idx.isLt
          rw [hb, Nat.mul_zero] at hlt; omega
        | succ _ => omega
      if ht : t.val < D then
        have hdiv_lt : idx.val / b < finProdNat D (fun i => f i.castSucc) :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ b))
        have hcast : (⟨t.val, ht⟩ : Fin D).castSucc = t := Fin.ext rfl
        hcast ▸ decodeFinProd D (fun i => f i.castSucc) ⟨idx.val / b, hdiv_lt⟩ ⟨t.val, ht⟩
      else
        have hteq : (⟨D, Nat.lt_succ_self D⟩ : Fin (D + 1)) = t := Fin.ext (by dsimp only; have := t.isLt; omega)
        hteq ▸ ⟨idx.val % b, Nat.mod_lt _ hb_pos⟩

theorem decodeFinProd_inj : ∀ {D : Nat} {f : Fin D → Nat} {x y : Fin (finProdNat D f)},
    (∀ t : Fin D, decodeFinProd D f x t = decodeFinProd D f y t) → x = y
  | 0, _, x, y, _ => Fin.ext (by have := x.isLt; have := y.isLt; simp [finProdNat] at *; omega)
  | D + 1, f, x, y, hxy => by
      let b := f ⟨D, Nat.lt_succ_self D⟩
      have hb_pos : 0 < b := by
        cases hb : b with
        | zero =>
          have hlt : x.val < finProdNat D (fun i => f i.castSucc) * b := x.isLt
          rw [hb, Nat.mul_zero] at hlt; omega
        | succ _ => omega
      have hlast := hxy ⟨D, Nat.lt_succ_self D⟩
      dsimp only [decodeFinProd] at hlast
      have hnot : ¬ (D < D) := Nat.lt_irrefl D
      simp only [hnot, ↓reduceDIte] at hlast
      have hmod : x.val % b = y.val % b := congrArg Fin.val hlast
      have hdiv_lt_x : x.val / b < finProdNat D (fun i => f i.castSucc) :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm _ b))
      have hdiv_lt_y : y.val / b < finProdNat D (fun i => f i.castSucc) :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq y.isLt (Nat.mul_comm _ b))
      have hdiv_eq : (⟨x.val / b, hdiv_lt_x⟩ : Fin (finProdNat D (fun i => f i.castSucc))) =
          ⟨y.val / b, hdiv_lt_y⟩ := by
        apply decodeFinProd_inj
        intro t
        have ht := hxy t.castSucc
        dsimp only [decodeFinProd] at ht
        have htlt : t.castSucc.val < D := t.isLt
        simp only [htlt, ↓reduceDIte] at ht
        exact Fin.ext (congrArg Fin.val ht)
      have hdiv : x.val / b = y.val / b := congrArg Fin.val hdiv_eq
      have hx := Nat.div_add_mod x.val b
      have hy := Nat.div_add_mod y.val b
      rw [hdiv, hmod] at hx
      exact Fin.ext (by omega)

/-! ### Section 3: Universal Shifted Baumert Strong-Product Homomorphism & Lift Theorem -/

/-- Interleaved Baumert contraction `π₀ : C_{n+2} → C_n` (`n ≥ 5`):
    `0 ↦ 0, 1 ↦ 1, 2 ↦ 0, 3 ↦ 1, x ≥ 4 ↦ x - 2`.
    Preserves `CycleNear` AND has strictly independent fibers `{0, 2}` and `{1, 3}`! -/
def baumertBaseMap (n : Nat) (hn : 5 ≤ n) (x : Fin (n + 2)) : Fin n :=
  if x.val = 0 then ⟨0, by omega⟩
  else if x.val = 1 then ⟨1, by omega⟩
  else if x.val = 2 then ⟨0, by omega⟩
  else if x.val = 3 then ⟨1, by omega⟩
  else ⟨x.val - 2, by have := x.isLt; omega⟩

theorem baumertBaseMap_hom {n : Nat} (hn : 5 ≤ n) {x y : Fin (n + 2)}
    (h : CycleNear (n + 2) x y) :
    CycleNear n (baumertBaseMap n hn x) (baumertBaseMap n hn y) := by
  have hx := x.isLt; have hy := y.isLt
  have hstep : ∀ a b : Fin (n + 2), (a.val + 1) % (n + 2) = b.val →
      CycleNear n (baumertBaseMap n hn a) (baumertBaseMap n hn b) := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    unfold baumertBaseMap CycleNear
    by_cases ha0 : a.val = 0
    · have hb1 : b.val = 1 := by rw [ha0] at hab; rw [Nat.mod_eq_of_lt (by omega)] at hab; omega
      simp only [ha0, hb1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      right; left; exact Nat.mod_eq_of_lt (by omega)
    · by_cases ha1 : a.val = 1
      · have hb2 : b.val = 2 := by rw [ha1] at hab; rw [Nat.mod_eq_of_lt (by omega)] at hab; omega
        simp only [ha1, hb2, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        right; right; exact Nat.mod_eq_of_lt (by omega)
      · by_cases ha2 : a.val = 2
        · have hb3 : b.val = 3 := by rw [ha2] at hab; rw [Nat.mod_eq_of_lt (by omega)] at hab; omega
          simp only [ha2, hb3, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
                     show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
          right; left; exact Nat.mod_eq_of_lt (by omega)
        · by_cases ha3 : a.val = 3
          · have hb4 : b.val = 4 := by rw [ha3] at hab; rw [Nat.mod_eq_of_lt (by omega)] at hab; omega
            simp only [ha3, hb4, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
                       show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte]
            right; left; exact Nat.mod_eq_of_lt (by omega)
          · by_cases halast : a.val = n + 1
            · have hb0 : b.val = 0 := by rw [halast, Nat.mod_self] at hab; omega
              have ha0' : n + 1 ≠ 0 := by omega
              have ha1' : n + 1 ≠ 1 := by omega
              have ha2' : n + 1 ≠ 2 := by omega
              have ha3' : n + 1 ≠ 3 := by omega
              simp only [halast, hb0, ha0', ha1', ha2', ha3', ↓reduceIte]
              right; left
              have : n + 1 - 2 + 1 = n := by omega
              rw [this, Nat.mod_self]
            · have hbval : b.val = a.val + 1 := by
                rw [Nat.mod_eq_of_lt (by omega)] at hab; omega
              have hb0 : a.val + 1 ≠ 0 := by omega
              have hb1 : a.val + 1 ≠ 1 := by omega
              have hb2 : a.val + 1 ≠ 2 := by omega
              have hb3 : a.val + 1 ≠ 3 := by omega
              simp only [hbval, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, ↓reduceIte]
              right; left
              rw [show a.val - 2 + 1 = a.val + 1 - 2 by omega, Nat.mod_eq_of_lt (by omega)]
  rcases h with heq | hxy | hyx
  · left; exact congrArg (fun z => (baumertBaseMap n hn z).val) (Fin.ext heq)
  · exact hstep x y hxy
  · rcases hstep y x hyx with h1 | h2 | h3
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)

theorem baumertBaseMap_fiber_indep {n : Nat} (hn : 5 ≤ n) {x y : Fin (n + 2)}
    (hne : x ≠ y) (heq : baumertBaseMap n hn x = baumertBaseMap n hn y) :
    ¬ CycleNear (n + 2) x y := by
  have hval := congrArg Fin.val heq
  have hx := x.isLt; have hy := y.isLt
  have hvne : x.val ≠ y.val := fun h => hne (Fin.ext h)
  have hval_simp : ∀ z : Fin (n + 2),
      (baumertBaseMap n hn z).val =
      if z.val = 0 ∨ z.val = 2 then 0 else if z.val = 1 ∨ z.val = 3 then 1 else z.val - 2 := by
    intro z; unfold baumertBaseMap
    rcases z with ⟨v, hv⟩
    match v with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | v' + 4 =>
      have h0 : v' + 4 ≠ 0 := by omega
      have h1 : v' + 4 ≠ 1 := by omega
      have h2 : v' + 4 ≠ 2 := by omega
      have h3 : v' + 4 ≠ 3 := by omega
      simp only [h0, h1, h2, h3, or_self, ↓reduceIte]
  rw [hval_simp x, hval_simp y] at hval
  have hpair : (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0) ∨
      (x.val = 1 ∧ y.val = 3) ∨ (x.val = 3 ∧ y.val = 1) := by
    by_cases hx02 : x.val = 0 ∨ x.val = 2 <;>
    by_cases hx13 : x.val = 1 ∨ x.val = 3 <;>
    by_cases hy02 : y.val = 0 ∨ y.val = 2 <;>
    by_cases hy13 : y.val = 1 ∨ y.val = 3 <;>
    simp only [hx02, hx13, hy02, hy13, ↓reduceIte] at hval <;> omega
  intro hc
  rcases hc with h0 | h1 | h2
  · exact hvne h0
  · rcases hpair with ⟨hx0, hy2⟩ | ⟨hx2, hy0⟩ | ⟨hx1, hy3⟩ | ⟨hx3, hy1⟩ <;>
    · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rcases hpair with ⟨hx0, hy2⟩ | ⟨hx2, hy0⟩ | ⟨hx1, hy3⟩ | ⟨hx3, hy1⟩ <;>
    · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega

/-- Shifted Baumert contraction `π_s : C_{n+2} → C_n` (`π_s(x) = (π₀(x) + s) mod n`). -/
def baumertShiftMap (n : Nat) (hn : 5 ≤ n) (s : Fin n) (x : Fin (n + 2)) : Fin n :=
  ⟨((baumertBaseMap n hn x).val + s.val) % n, Nat.mod_lt _ (by omega)⟩

theorem baumertShiftMap_hom {n : Nat} (hn : 5 ≤ n) (s : Fin n) {x y : Fin (n + 2)}
    (h : CycleNear (n + 2) x y) :
    CycleNear n (baumertShiftMap n hn s x) (baumertShiftMap n hn s y) := by
  have hb := baumertBaseMap_hom hn h
  unfold baumertShiftMap CycleNear at hb ⊢
  rcases hb with h0 | h1 | h2
  · left; dsimp only; rw [h0]
  · right; left; dsimp only
    rw [Nat.mod_add_mod, show (baumertBaseMap n hn x).val + s.val + 1 =
        (baumertBaseMap n hn x).val + 1 + s.val by omega,
        ← Nat.mod_add_mod, h1]
  · right; right; dsimp only
    rw [Nat.mod_add_mod, show (baumertBaseMap n hn y).val + s.val + 1 =
        (baumertBaseMap n hn y).val + 1 + s.val by omega,
        ← Nat.mod_add_mod, h2]

theorem baumertShiftMap_fiber_indep {n : Nat} (hn : 5 ≤ n) (s : Fin n) {x y : Fin (n + 2)}
    (hne : x ≠ y) (heq : baumertShiftMap n hn s x = baumertShiftMap n hn s y) :
    ¬ CycleNear (n + 2) x y := by
  apply baumertBaseMap_fiber_indep hn hne
  apply Fin.ext
  have hval := congrArg Fin.val heq
  dsimp only [baumertShiftMap] at hval
  have ha := (baumertBaseMap n hn x).isLt
  have hb := (baumertBaseMap n hn y).isLt
  have hs := s.isLt
  by_cases ha' : (baumertBaseMap n hn x).val + s.val < n <;>
  by_cases hb' : (baumertBaseMap n hn y).val + s.val < n
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hval; omega
  · have hbm : ((baumertBaseMap n hn y).val + s.val) % n = (baumertBaseMap n hn y).val + s.val - n := by
      calc ((baumertBaseMap n hn y).val + s.val) % n
          = (((baumertBaseMap n hn y).val + s.val - n) + n) % n := by congr 1; omega
        _ = ((baumertBaseMap n hn y).val + s.val - n) % n := Nat.add_mod_right _ n
        _ = (baumertBaseMap n hn y).val + s.val - n := Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_of_lt ha', hbm] at hval; omega
  · have ham : ((baumertBaseMap n hn x).val + s.val) % n = (baumertBaseMap n hn x).val + s.val - n := by
      calc ((baumertBaseMap n hn x).val + s.val) % n
          = (((baumertBaseMap n hn x).val + s.val - n) + n) % n := by congr 1; omega
        _ = ((baumertBaseMap n hn x).val + s.val - n) % n := Nat.add_mod_right _ n
        _ = (baumertBaseMap n hn x).val + s.val - n := Nat.mod_eq_of_lt (by omega)
    rw [ham, Nat.mod_eq_of_lt hb'] at hval; omega
  · have ham : ((baumertBaseMap n hn x).val + s.val) % n = (baumertBaseMap n hn x).val + s.val - n := by
      calc ((baumertBaseMap n hn x).val + s.val) % n
          = (((baumertBaseMap n hn x).val + s.val - n) + n) % n := by congr 1; omega
        _ = ((baumertBaseMap n hn x).val + s.val - n) % n := Nat.add_mod_right _ n
        _ = (baumertBaseMap n hn x).val + s.val - n := Nat.mod_eq_of_lt (by omega)
    have hbm : ((baumertBaseMap n hn y).val + s.val) % n = (baumertBaseMap n hn y).val + s.val - n := by
      calc ((baumertBaseMap n hn y).val + s.val) % n
          = (((baumertBaseMap n hn y).val + s.val - n) + n) % n := by congr 1; omega
        _ = ((baumertBaseMap n hn y).val + s.val - n) % n := Nat.add_mod_right _ n
        _ = (baumertBaseMap n hn y).val + s.val - n := Nat.mod_eq_of_lt (by omega)
    rw [ham, hbm] at hval; omega

/-- Fiber size of `π_s` at vertex `u ∈ Fin n`: `2` if `u ∈ {s, (s + 1) mod n}`, else `1`. -/
def baumertWeight (n : Nat) (s u : Fin n) : Nat :=
  if u.val = s.val ∨ u.val = (s.val + 1) % n then 2 else 1

/-- Explicit constructive fiber lift `Fin (baumertWeight n s u) → Fin (n + 2)` inverting `π_s`. -/
def baumertFiberLift (n : Nat) (hn : 5 ≤ n) (s u : Fin n)
    (b : Fin (baumertWeight n s u)) : Fin (n + 2) :=
  if u.val = s.val then
    if b.val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
  else if u.val = (s.val + 1) % n then
    if b.val = 0 then ⟨1, by omega⟩ else ⟨3, by omega⟩
  else
    ⟨((u.val + n - s.val) % n) + 2, by have := Nat.mod_lt (u.val + n - s.val) (by omega : 0 < n); omega⟩

theorem baumertFiberLift_right_inv {n : Nat} (hn : 5 ≤ n) (s u : Fin n)
    (b : Fin (baumertWeight n s u)) :
    baumertShiftMap n hn s (baumertFiberLift n hn s u b) = u := by
  apply Fin.ext
  have hu := u.isLt; have hs := s.isLt
  unfold baumertShiftMap baumertFiberLift baumertBaseMap
  by_cases h0 : u.val = s.val
  · simp only [h0, ↓reduceIte]
    by_cases hb : b.val = 0
    · simp only [hb, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt hs]
    · simp only [hb, ↓reduceIte, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
                 Nat.zero_add, Nat.mod_eq_of_lt hs]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : u.val = (s.val + 1) % n
    · simp only [h1, ↓reduceIte]
      by_cases hb : b.val = 0
      · simp only [hb, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, Nat.add_comm 1 s.val]
      · simp only [hb, ↓reduceIte, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
                   show (3 : Nat) ≠ 2 by decide, Nat.add_comm 1 s.val]
    · simp only [h1, ↓reduceIte]
      let r := (u.val + n - s.val) % n
      have hr_lt : r < n := Nat.mod_lt _ (by omega)
      have hr_add : (r + s.val) % n = u.val := by
        dsimp only [r]
        rw [Nat.mod_add_mod, show u.val + n - s.val + s.val = u.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hu]
      have hr_ne0 : r ≠ 0 := by
        intro hz; rw [hz, Nat.zero_add, Nat.mod_eq_of_lt hs] at hr_add; exact h0 hr_add.symm
      have hr_ne1 : r ≠ 1 := by
        intro h1'; rw [h1', Nat.add_comm 1 s.val] at hr_add; exact h1 hr_add.symm
      have hge4 : 4 ≤ r + 2 := by omega
      have hne0 : r + 2 ≠ 0 := by omega
      have hne1 : r + 2 ≠ 1 := by omega
      have hne2 : r + 2 ≠ 2 := by omega
      have hne3 : r + 2 ≠ 3 := by omega
      change (((if r + 2 = 0 then (⟨0, by omega⟩ : Fin n)
               else if r + 2 = 1 then ⟨1, by omega⟩
               else if r + 2 = 2 then ⟨0, by omega⟩
               else if r + 2 = 3 then ⟨1, by omega⟩
               else ⟨r + 2 - 2, by omega⟩).val + s.val) % n) = u.val
      simp only [hne0, hne1, hne2, hne3, ↓reduceIte, Nat.add_sub_cancel]
      exact hr_add

theorem baumertFiberLift_inj {n : Nat} (hn : 5 ≤ n) (s u : Fin n)
    {b1 b2 : Fin (baumertWeight n s u)}
    (heq : baumertFiberLift n hn s u b1 = baumertFiberLift n hn s u b2) : b1 = b2 := by
  apply Fin.ext
  have hb1 := b1.isLt; have hb2 := b2.isLt
  have hval := congrArg Fin.val heq
  unfold baumertFiberLift at hval
  unfold baumertWeight at hb1 hb2
  by_cases h0 : u.val = s.val
  · simp only [h0, true_or, ↓reduceIte] at hval hb1 hb2
    by_cases h1 : b1.val = 0 <;> by_cases h2 : b2.val = 0 <;> simp_all <;> omega
  · by_cases h1 : u.val = (s.val + 1) % n
    · simp only [h1, or_true, ↓reduceIte] at hval hb1 hb2
      by_cases hb1' : b1.val = 0 <;> by_cases hb2' : b2.val = 0 <;> simp_all <;> omega
    · simp only [h0, h1, or_self, ↓reduceIte] at hb1 hb2
      omega

/-- **CROWN THEOREM 2A — UNIVERSAL SHIFTED BAUMERT STRONG-PRODUCT LIFT THEOREM:**
    For EVERY `n ≥ 5`, EVERY dimension `D`, EVERY vector of cyclic shifts `s : Fin D → Fin n`,
    and EVERY independent set `enc : Fin M → (Fin D → Fin n)` in `C_n^{⊠D}`,
    the fiber preimage under `∏_t π_{s_t}` is an EXPLICIT independent set in `C_{n+2}^{⊠D}`
    of exact cardinality `∑_{i < M} ∏_{t < D} baumertWeight n (s t) (enc i t)`! -/
theorem shifted_baumert_strong_product_lift_indep {n D M : Nat} (hn : 5 ≤ n)
    (s : Fin D → Fin n)
    (enc : Fin M → (Fin D → Fin n))
    (hindep : ∀ i j : Fin M, i ≠ j → ¬ (∀ t : Fin D, CycleNear n (enc i t) (enc j t))) :
    HasCycleStrongPowIndep (n + 2) D
      (finSumNat M (fun i => finProdNat D (fun t => baumertWeight n (s t) (enc i t)))) := by
  let w : Fin M → Nat := fun i => finProdNat D (fun t => baumertWeight n (s t) (enc i t))
  let encLift : Fin (finSumNat M w) → (Fin D → Fin (n + 2)) := fun idx t =>
    let p := decodeFinSum M w idx
    let bits := decodeFinProd D (fun t' => baumertWeight n (s t') (enc p.1 t')) p.2
    baumertFiberLift n hn (s t) (enc p.1 t) (bits t)
  refine ⟨encLift, fun x y hne hall => ?_⟩
  let px := decodeFinSum M w x
  let py := decodeFinSum M w y
  by_cases hbase : px.1 = py.1
  · -- Same base codeword: some coordinate differs in the fiber ⇒ independent fiber!
    have hsnd_ne : ¬ (∀ t : Fin D,
        (decodeFinProd D (fun t' => baumertWeight n (s t') (enc px.1 t')) px.2 t).val =
        (decodeFinProd D (fun t' => baumertWeight n (s t') (enc py.1 t')) py.2 t).val) := by
      intro halleq
      apply hne
      apply decodeFinSum_inj (M := M) (w := w)
      change px = py
      cases hpx : px with
      | mk ix bx =>
        cases hpy : py with
        | mk iy by_ =>
          rw [hpx, hpy] at hbase halleq
          dsimp only at hbase
          subst hbase
          congr 1
          apply decodeFinProd_inj
          intro t; exact Fin.ext (halleq t)
    -- Extract coordinate t where bits differ (finite decidable search over Fin D!)
    have hex : ∃ t : Fin D,
        (decodeFinProd D (fun t' => baumertWeight n (s t') (enc px.1 t')) px.2 t).val ≠
        (decodeFinProd D (fun t' => baumertWeight n (s t') (enc py.1 t')) py.2 t).val := by
      by_cases h : ∃ t : Fin D,
          (decodeFinProd D (fun t' => baumertWeight n (s t') (enc px.1 t')) px.2 t).val ≠
          (decodeFinProd D (fun t' => baumertWeight n (s t') (enc py.1 t')) py.2 t).val
      · exact h
      · exfalso; apply hsnd_ne; intro t
        by_cases he : (decodeFinProd D (fun t' => baumertWeight n (s t') (enc px.1 t')) px.2 t).val =
            (decodeFinProd D (fun t' => baumertWeight n (s t') (enc py.1 t')) py.2 t).val
        · exact he
        · exact absurd ⟨t, he⟩ h
    obtain ⟨t, htne⟩ := hex
    have hnear := hall t
    have hsame_img : baumertShiftMap n hn (s t) (encLift x t) =
        baumertShiftMap n hn (s t) (encLift y t) := by
      dsimp only [encLift]
      change baumertShiftMap n hn (s t) (baumertFiberLift n hn (s t) (enc px.1 t) _) =
        baumertShiftMap n hn (s t) (baumertFiberLift n hn (s t) (enc py.1 t) _)
      rw [baumertFiberLift_right_inv, baumertFiberLift_right_inv, hbase]
    have hlift_ne : encLift x t ≠ encLift y t := by
      intro heq
      dsimp only [encLift] at heq
      change baumertFiberLift n hn (s t) (enc px.1 t)
          (decodeFinProd D (fun t' => baumertWeight n (s t') (enc px.1 t')) px.2 t) =
        baumertFiberLift n hn (s t) (enc py.1 t)
          (decodeFinProd D (fun t' => baumertWeight n (s t') (enc py.1 t')) py.2 t) at heq
      have hcast : ∀ (i1 i2 : Fin M) (hi : i1 = i2)
          (b1 : Fin (baumertWeight n (s t) (enc i1 t)))
          (b2 : Fin (baumertWeight n (s t) (enc i2 t))),
          baumertFiberLift n hn (s t) (enc i1 t) b1 = baumertFiberLift n hn (s t) (enc i2 t) b2 →
          b1.val = b2.val := by
        intro i1 i2 hi b1 b2 heq'; subst hi
        exact congrArg Fin.val (baumertFiberLift_inj hn (s t) (enc i1 t) heq')
      exact htne (hcast px.1 py.1 hbase _ _ heq)
    exact baumertShiftMap_fiber_indep hn (s t) hlift_ne hsame_img hnear
  · -- Different base codewords: push CycleNear down through π_{s_t}!
    apply hindep px.1 py.1 hbase
    intro t
    have h1 := baumertShiftMap_hom hn (s t) (hall t)
    dsimp only [encLift] at h1
    change CycleNear n
      (baumertShiftMap n hn (s t) (baumertFiberLift n hn (s t) (enc px.1 t) _))
      (baumertShiftMap n hn (s t) (baumertFiberLift n hn (s t) (enc py.1 t) _)) at h1
    rwa [baumertFiberLift_right_inv, baumertFiberLift_right_inv] at h1

/-! ### Section 4: Exact Shifted Pair-Block Weight Theorem & `O(1)` GCD-Aware Hit-Count -/

/-- **Exact Shifted Pair-Block Weight Theorem (`shifted_pair_block_weight_exact`):**
    For EVERY odd `n = 2h + 1 ≥ 9` and EVERY tag `z < n`, summing the Baumert product weight
    `w_0(u) · w_1((2u + z) mod n)` over all `u ∈ Fin n` yields EXACTLY `n + 5` when
    `z ∈ {0, 1, 2, n - 1}` and `n + 4` otherwise! -/
theorem shifted_pair_block_weight_exact {h z : Nat} (hh : 4 ≤ h) (hz : z < 2 * h + 1) :
    let n := 2 * h + 1
    let s0 : Fin n := ⟨0, by omega⟩
    let s1 : Fin n := ⟨1, by omega⟩
    finSumNat n (fun u =>
      baumertWeight n s0 u * baumertWeight n s1 ⟨(2 * u.val + z) % n, Nat.mod_lt _ (by omega)⟩) =
    if z < 3 ∨ z = n - 1 then n + 5 else n + 4 := by
  let n := 2 * h + 1
  let s0 : Fin n := ⟨0, by omega⟩
  let s1 : Fin n := ⟨1, by omega⟩
  have hn9 : 9 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  let f : Fin n → Nat := fun u => if u.val = 0 ∨ u.val = 1 then 1 else 0
  let g : Fin n → Nat := fun u =>
    if (2 * u.val + z) % n = 1 ∨ (2 * u.val + z) % n = 2 then 1 else 0
  have hprod : ∀ u : Fin n,
      baumertWeight n s0 u * baumertWeight n s1 ⟨(2 * u.val + z) % n, Nat.mod_lt _ hn_pos⟩ =
      (1 + f u) + (g u + f u * g u) := by
    intro u
    unfold baumertWeight
    have h01 : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
    have h12 : (1 + 1) % n = 2 := Nat.mod_eq_of_lt (by omega)
    dsimp only [s0, s1, f, g]
    rw [h01, h12]
    by_cases hf : u.val = 0 ∨ u.val = 1 <;>
    by_cases hg : (2 * u.val + z) % n = 1 ∨ (2 * u.val + z) % n = 2 <;>
    simp only [hf, hg, ↓reduceIte]
  change finSumNat n (fun u =>
    baumertWeight n s0 u * baumertWeight n s1 ⟨(2 * u.val + z) % n, Nat.mod_lt _ hn_pos⟩) = _
  rw [finSumNat_congr hprod, finSumNat_add, finSumNat_add, finSumNat_add, finSumNat_const, Nat.mul_one]
  -- 1. ∑ f = 2
  have hsum_f : finSumNat n f = 2 := by
    have heq : finSumNat n f =
        finSumNat n (fun u : Fin n => if u = ⟨0, hn_pos⟩ then 1 else 0) +
        finSumNat n (fun u : Fin n => if u = ⟨1, by omega⟩ then 1 else 0) := by
      rw [← finSumNat_add]; apply finSumNat_congr; intro u
      dsimp only [f]
      by_cases h0 : u = ⟨0, hn_pos⟩
      · subst h0; simp
      · by_cases h1 : u = ⟨1, by omega⟩
        · subst h1; simp
        · have hv0 : u.val ≠ 0 := fun hv => h0 (Fin.ext hv)
          have hv1 : u.val ≠ 1 := fun hv => h1 (Fin.ext hv)
          have hnor : ¬ (u.val = 0 ∨ u.val = 1) := by omega
          simp only [h0, h1, hnor, ↓reduceIte]
    rw [heq, finSumNat_single, finSumNat_single]
  -- 2. ∑ g = 2 via bijection u ↦ (2u + z) % n (inverse v ↦ ((h + 1) * (v + n - z)) % n)
  have hsum_g : finSumNat n g = 2 := by
    let σ : Fin n → Fin n := fun u => ⟨(2 * u.val + z) % n, Nat.mod_lt _ hn_pos⟩
    let τ : Fin n → Fin n := fun v => ⟨((h + 1) * (v.val + n - z)) % n, Nat.mod_lt _ hn_pos⟩
    have h2inv : (2 * (h + 1)) % n = 1 := by
      have : 2 * (h + 1) = 1 + n := by dsimp only [n]; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hστ : ∀ v : Fin n, σ (τ v) = v := by
      intro v; apply Fin.ext; dsimp only [σ, τ]
      have h1 : (2 * (((h + 1) * (v.val + n - z)) % n)) % n = (v.val + n - z) % n := by
        rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_mod, h2inv, Nat.one_mul, Nat.mod_mod]
      rw [Nat.add_mod, h1, ← Nat.add_mod,
          show v.val + n - z + z = v.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    have hτσ : ∀ u : Fin n, τ (σ u) = u := by
      intro u; apply Fin.ext; dsimp only [σ, τ]
      have hsub : ((2 * u.val + z) % n + n - z) % n = (2 * u.val) % n := by
        have hlt : z < n := hz
        have h1 : (2 * u.val + z) % n + n - z + z = (2 * u.val + z) % n + n := by omega
        have h2 : ((2 * u.val + z) % n + n - z) % n = (((2 * u.val + z) % n + n - z) + 0) % n := by simp
        -- Add (n - z) mod n directly
        have h3 : (2 * u.val + z) % n + n - z = (2 * u.val + z) % n + (n - z) := by omega
        rw [h3, Nat.mod_add_mod, show 2 * u.val + z + (n - z) = 2 * u.val + n by omega, Nat.add_mod_right]
      rw [Nat.mul_mod, hsub, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm (h + 1) 2,
          Nat.mul_mod, h2inv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt u.isLt]
    have hgb : finSumNat n g =
        finSumNat n (fun v : Fin n => if v.val = 1 ∨ v.val = 2 then 1 else 0) :=
      finSumNat_bijective σ τ hστ hτσ (fun v => if v.val = 1 ∨ v.val = 2 then 1 else 0)
    rw [hgb]
    have heq : finSumNat n (fun v : Fin n => if v.val = 1 ∨ v.val = 2 then 1 else 0) =
        finSumNat n (fun v : Fin n => if v = ⟨1, by omega⟩ then 1 else 0) +
        finSumNat n (fun v : Fin n => if v = ⟨2, by omega⟩ then 1 else 0) := by
      rw [← finSumNat_add]; apply finSumNat_congr; intro v
      by_cases h1 : v = ⟨1, by omega⟩
      · subst h1; simp
      · by_cases h2 : v = ⟨2, by omega⟩
        · subst h2; simp
        · have hv1 : v.val ≠ 1 := fun hv => h1 (Fin.ext hv)
          have hv2 : v.val ≠ 2 := fun hv => h2 (Fin.ext hv)
          simp [h1, h2, hv1, hv2]
    rw [heq, finSumNat_single, finSumNat_single]
  -- 3. ∑ f * g = g(0) + g(1) = if z ∈ {0, 1, 2, n - 1} then 1 else 0
  have hsum_fg : finSumNat n (fun u => f u * g u) = if z < 3 ∨ z = n - 1 then 1 else 0 := by
    have heq : finSumNat n (fun u => f u * g u) =
        finSumNat n (fun u : Fin n => if u = ⟨0, hn_pos⟩ then g ⟨0, hn_pos⟩ else 0) +
        finSumNat n (fun u : Fin n => if u = ⟨1, by omega⟩ then g ⟨1, by omega⟩ else 0) := by
      rw [← finSumNat_add]; apply finSumNat_congr; intro u
      by_cases h0 : u = ⟨0, hn_pos⟩
      · subst h0; simp [f]
      · by_cases h1 : u = ⟨1, by omega⟩
        · subst h1; simp [f]
        · have hv0 : u.val ≠ 0 := fun hv => h0 (Fin.ext hv)
          have hv1 : u.val ≠ 1 := fun hv => h1 (Fin.ext hv)
          have hnor : ¬ (u.val = 0 ∨ u.val = 1) := by omega
          dsimp only [f]
          simp only [h0, h1, hnor, ↓reduceIte, Nat.zero_mul]
    rw [heq, finSumNat_single, finSumNat_single]
    dsimp only [g]
    have hz0 : (2 * 0 + z) % n = z := by rw [Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt hz]
    rw [hz0]
    by_cases h0 : z = 0
    · subst h0; rw [Nat.mod_eq_of_lt (by omega)]; simp
    · by_cases h1 : z = 1
      · subst h1; rw [Nat.mod_eq_of_lt (by omega)]; simp
      · by_cases h2 : z = 2
        · subst h2; rw [Nat.mod_eq_of_lt (by omega)]; simp
        · by_cases hm1 : z = n - 1
          · rw [hm1, show 2 * 1 + (n - 1) = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hne1 : n - 1 ≠ 1 := by omega
            have hne2 : n - 1 ≠ 2 := by omega
            simp [hne1, hne2]
          · by_cases hm2 : z = n - 2
            · rw [hm2, show 2 * 1 + (n - 2) = n by omega, Nat.mod_self]
              have hne : ¬ (n - 2 < 3 ∨ n - 2 = n - 1) := by omega
              have hne1 : n - 2 ≠ 1 := by omega
              have hne2 : n - 2 ≠ 2 := by omega
              simp [hne, hne1, hne2]
            · have hlt : 2 * 1 + z < n := by omega
              rw [Nat.mod_eq_of_lt hlt]
              have hneA : ¬ (z = 1 ∨ z = 2) := by omega
              have hneB : ¬ (2 * 1 + z = 1 ∨ 2 * 1 + z = 2) := by omega
              have hneC : ¬ (z < 3 ∨ z = n - 1) := by omega
              simp only [hneA, hneB, hneC, ↓reduceIte]
  rw [hsum_f, hsum_g, hsum_fg]
  split <;> omega

/-- Modular inverse for coprime integers: if `Nat.Coprime c m` and `0 < m`, then
    `∃ inv < m, (c * inv) % m = 1 % m`. -/
private theorem coprime_mod_inv {c m : Nat} (hm : 0 < m) (hcop : Nat.Coprime c m) :
    ∃ inv : Nat, inv < m ∧ (c * inv) % m = 1 % m := by
  by_cases hm1 : m = 1
  · subst hm1; exact ⟨0, by decide, by simp⟩
  have hm2 : 2 ≤ m := by omega
  have hinj_le : ∀ a b : Fin m, a.val ≤ b.val → (c * a.val) % m = (c * b.val) % m → a.val = b.val := by
    intro a b hle hab
    have hdiff : (c * (b.val - a.val)) % m = 0 := by
      have heq : c * a.val + c * (b.val - a.val) = c * b.val := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
      have h1 : (c * a.val + c * (b.val - a.val)) % m = (c * a.val) % m := by rw [heq, ← hab]
      have h2 : (c * a.val) % m + (c * (b.val - a.val)) % m < 2 * m := by
        have := Nat.mod_lt (c * a.val) hm; have := Nat.mod_lt (c * (b.val - a.val)) hm; omega
      have h3 := Nat.add_mod (c * a.val) (c * (b.val - a.val)) m
      rw [h1] at h3
      by_cases hlt : (c * a.val) % m + (c * (b.val - a.val)) % m < m
      · rw [Nat.mod_eq_of_lt hlt] at h3; omega
      · have hsub := Nat.sub_add_cancel (show m ≤ (c * a.val) % m + (c * (b.val - a.val)) % m by omega)
        have hmod : ((c * a.val) % m + (c * (b.val - a.val)) % m) % m =
            (c * a.val) % m + (c * (b.val - a.val)) % m - m := by
          calc ((c * a.val) % m + (c * (b.val - a.val)) % m) % m
              = ((c * a.val) % m + (c * (b.val - a.val)) % m - m + m) % m := by rw [hsub]
            _ = ((c * a.val) % m + (c * (b.val - a.val)) % m - m) % m := Nat.add_mod_right _ m
            _ = (c * a.val) % m + (c * (b.val - a.val)) % m - m := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at h3
        have := Nat.mod_lt (c * (b.val - a.val)) hm; omega
    have hdvd : m ∣ c * (b.val - a.val) := Nat.dvd_of_mod_eq_zero hdiff
    have hdvd2 : m ∣ b.val - a.val := (Nat.coprime_comm.mp hcop).dvd_of_dvd_mul_left hdvd
    by_cases h0 : b.val - a.val = 0
    · omega
    · exfalso; have := Nat.le_of_dvd (by omega) hdvd2; have := b.isLt; omega
  have hinj : ∀ a b : Fin m, (c * a.val) % m = (c * b.val) % m → a = b := by
    intro a b hab; apply Fin.ext
    by_cases hle : a.val ≤ b.val
    · exact hinj_le a b hle hab
    · exact (hinj_le b a (by omega) hab.symm).symm
  let hit : Fin m → Nat := fun y => finSumNat m (fun i => if (c * i.val) % m = y.val then 1 else 0)
  have hhit_le : ∀ y : Fin m, hit y ≤ 1 := by
    intro y
    by_cases hex : ∃ i : Fin m, (c * i.val) % m = y.val
    · obtain ⟨i0, hi0⟩ := hex
      have hcongr : hit y = finSumNat m (fun i : Fin m => if i = i0 then 1 else 0) := by
        apply finSumNat_congr; intro i
        by_cases h : i = i0
        · subst h; simp [hi0]
        · have hne : (c * i.val) % m ≠ y.val := fun heq => h (hinj i i0 (heq.trans hi0.symm))
          simp [h, hne]
      rw [hcongr, finSumNat_single]; exact Nat.le_refl 1
    · have hcongr : hit y = finSumNat m (fun _ => 0) := by
        apply finSumNat_congr; intro i
        have hne : (c * i.val) % m ≠ y.val := fun heq => hex ⟨i, heq⟩
        simp [hne]
      rw [hcongr, finSumNat_const, Nat.mul_zero]; omega
  have hsum_hit : finSumNat m hit = m := by
    unfold hit; rw [finSumNat_comm]
    have hinner : ∀ i : Fin m,
        finSumNat m (fun y : Fin m => if (c * i.val) % m = y.val then 1 else 0) = 1 := by
      intro i
      have hcongr : finSumNat m (fun y : Fin m => if (c * i.val) % m = y.val then 1 else 0) =
          finSumNat m (fun y : Fin m => if y = ⟨(c * i.val) % m, Nat.mod_lt _ hm⟩ then 1 else 0) := by
        apply finSumNat_congr; intro y
        by_cases h : y = ⟨(c * i.val) % m, Nat.mod_lt _ hm⟩
        · subst h; simp
        · have hne : (c * i.val) % m ≠ y.val := fun heq => h (Fin.ext heq.symm)
          simp [h, hne]
      rw [hcongr, finSumNat_single]
    rw [finSumNat_congr hinner, finSumNat_const, Nat.mul_one]
  let y1 : Fin m := ⟨1, by omega⟩
  have hhit1 : hit y1 = 1 := by
    by_cases h0 : hit y1 = 0
    · exfalso
      have hle_all : ∀ y : Fin m, hit y ≤ if y = y1 then 0 else 1 := by
        intro y
        by_cases hy : y = y1
        · subst hy; simp [h0]
        · simp only [hy, ↓reduceIte]; exact hhit_le y
      have h1 := finSumNat_le_finSumNat hle_all
      have h2 : finSumNat m (fun y : Fin m => if y = y1 then 0 else 1) +
          finSumNat m (fun y : Fin m => if y = y1 then 1 else 0) =
          finSumNat m (fun _ : Fin m => 1) := by
        rw [← finSumNat_add]; apply finSumNat_congr; intro y
        by_cases hy : y = y1 <;> simp [hy]
      rw [finSumNat_single, finSumNat_const, Nat.mul_one] at h2
      rw [hsum_hit] at h1; omega
    · have := hhit_le y1; omega
  by_cases hex : ∃ i : Fin m, (c * i.val) % m = 1
  · obtain ⟨i, hi⟩ := hex; exact ⟨i.val, i.isLt, by rw [hi, Nat.mod_eq_of_lt (by omega)]⟩
  · exfalso
    have hcongr : hit y1 = finSumNat m (fun _ => 0) := by
      apply finSumNat_congr; intro i
      have hne : (c * i.val) % m ≠ 1 := fun heq => hex ⟨i, heq⟩
      simp [y1, hne]
    rw [hcongr, finSumNat_const, Nat.mul_zero] at hhit1; omega

/-- Helper: counting elements `< k` inside `Fin m` (`k ≤ m`) equals `k`. -/
private theorem finSumNat_count_lt {m k : Nat} (hk : k ≤ m) :
    finSumNat m (fun r : Fin m => if r.val < k then 1 else 0) = k := by
  induction m generalizing k with
  | zero => have hk0 : k = 0 := by omega
            subst hk0; rfl
  | succ m ih =>
    simp only [finSumNat]
    by_cases hkm : k ≤ m
    · have hnot : ¬ (m < k) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_zero]
      exact ih hkm
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      simp only [Nat.lt_succ_self, ↓reduceIte]
      have hcongr : finSumNat m (fun i : Fin m => if i.castSucc.val < m + 1 then 1 else 0) =
          finSumNat m (fun _ : Fin m => 1) := by
        apply finSumNat_congr; intro i
        have hlt : i.val < m + 1 := by have := i.isLt; omega
        simp [Fin.castSucc, hlt]
      rw [hcongr, finSumNat_const, Nat.mul_one]

/-- Helper: counting elements `≥ k` inside `Fin m` (`k ≤ m`) equals `m - k`. -/
private theorem finSumNat_count_ge {m k : Nat} (hk : k ≤ m) :
    finSumNat m (fun r : Fin m => if k ≤ r.val then 1 else 0) = m - k := by
  have hsum : finSumNat m (fun r : Fin m => if r.val < k then 1 else 0) +
      finSumNat m (fun r : Fin m => if k ≤ r.val then 1 else 0) =
      finSumNat m (fun _ : Fin m => 1) := by
    rw [← finSumNat_add]; apply finSumNat_congr; intro r
    by_cases h : r.val < k
    · have hn : ¬ (k ≤ r.val) := by omega
      simp [h, hn]
    · have hg : k ≤ r.val := by omega
      simp [h, hg]
  rw [finSumNat_count_lt hk, finSumNat_const, Nat.mul_one] at hsum; omega

/-- Helper: splitting a `Fin (a * b)` sum into `Fin a × Fin b` (via `q * b + r`). -/
private theorem finSumNat_mul_split {a b : Nat} (f : Fin (a * b) → Nat) :
    finSumNat (a * b) f =
      finSumNat a (fun q => finSumNat b (fun r =>
        f ⟨q.val * b + r.val, by
          have hq : q.val + 1 ≤ a := q.isLt
          have hmul : (q.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hq
          rw [Nat.add_mul, Nat.one_mul] at hmul
          have := r.isLt; omega⟩)) := by
  have hrew : ∀ (n1 n2 : Nat) (hn : n1 = n2) (g1 : Fin n1 → Nat) (g2 : Fin n2 → Nat),
      (∀ i : Fin n1, g1 i = g2 ⟨i.val, hn ▸ i.isLt⟩) → finSumNat n1 g1 = finSumNat n2 g2 := by
    intro n1 n2 hn; subst hn; intro g1 g2 h; exact finSumNat_congr h
  induction a with
  | zero =>
    rw [hrew (0 * b) 0 (Nat.zero_mul b) f (fun i => Fin.elim0 i)
      (fun i => False.elim (Nat.not_lt_zero i.val (by simpa [Nat.zero_mul] using i.isLt)))]
    rfl
  | succ a ih =>
    have hsplit : ∀ (m k : Nat) (g : Fin (m + k) → Nat),
        finSumNat (m + k) g =
          finSumNat m (fun i => g ⟨i.val, by have := i.isLt; omega⟩) +
          finSumNat k (fun j => g ⟨m + j.val, by have := j.isLt; omega⟩) := by
      intro m k
      induction k with
      | zero => intro g; simp [finSumNat]
      | succ k ihk =>
        intro g
        change finSumNat (m + k) (fun i => g i.castSucc) + g ⟨m + k, Nat.lt_succ_self _⟩ = _
        rw [ihk (fun i => g i.castSucc)]
        have h1 : finSumNat m (fun i => g (⟨i.val, by have := i.isLt; omega⟩ : Fin (m + k)).castSucc) =
            finSumNat m (fun i => g ⟨i.val, by have := i.isLt; omega⟩) := finSumNat_congr (fun _ => rfl)
        have h2 : finSumNat k (fun j => g (⟨m + j.val, by have := j.isLt; omega⟩ : Fin (m + k)).castSucc) =
            finSumNat k (fun j => g ⟨m + j.castSucc.val, by have := j.isLt; omega⟩) := finSumNat_congr (fun _ => rfl)
        rw [h1, h2]
        simp only [finSumNat]
        omega
    have heq : (a + 1) * b = a * b + b := by rw [Nat.add_mul, Nat.one_mul]
    rw [hrew ((a + 1) * b) (a * b + b) heq f (fun i => f ⟨i.val, heq.symm ▸ i.isLt⟩) (fun _ => rfl)]
    rw [hsplit (a * b) b, ih]
    simp only [finSumNat]
    rfl

/-- Exact `O(1)` closed-form count of indices `i ∈ Fin M` whose tag `⌊n · ((c · i) mod M) / M⌋`
    lies in `{0, 1, 2, n - 1}`. -/
def exactHitO1 (n M c : Nat) : Nat :=
  let g := Nat.gcd c M
  g * (((3 * M - 1) / (n * g) + 1) + (M / g - ((n - 1) * M + n * g - 1) / (n * g)))

/-- **CROWN THEOREM 2B — EXACT `O(1)` GCD-AWARE HIT-COUNT THEOREM:**
    For EVERY `n ≥ 9`, `M ≥ 1`, and ANY multiplier `c : Nat`:
    `# { i ∈ Fin M | ⌊n · ((c · i) mod M) / M⌋ ∈ {0, 1, 2, n - 1} } = exactHitO1 n M c`!
    Eliminates all `O(M)` verification loops (`M > 1.2 × 10⁶`) in favor of `O(1)` arithmetic! -/
theorem gcd_hit_count_exact {n M c : Nat} (hn : 9 ≤ n) (hM : 0 < M) :
    finSumNat M (fun i =>
      let z := n * ((c * i.val) % M) / M
      if z < 3 ∨ z = n - 1 then 1 else 0) = exactHitO1 n M c := by
  let g := Nat.gcd c M
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right c hM
  have hg_dvd_c : g ∣ c := Nat.gcd_dvd_left c M
  have hg_dvd_M : g ∣ M := Nat.gcd_dvd_right c M
  let m' := M / g
  let c' := c / g
  have hgm : g * m' = M := Nat.mul_div_cancel' hg_dvd_M
  have hgc : g * c' = c := Nat.mul_div_cancel' hg_dvd_c
  have hm'_pos : 0 < m' := by
    cases hm : m' with
    | zero => rw [hm, Nat.mul_zero] at hgm; omega
    | succ _ => omega
  have hcop : Nat.Coprime c' m' := Nat.coprime_div_gcd_div_gcd hg_pos
  let ind : Nat → Nat := fun x =>
    let z := n * x / M
    if z < 3 ∨ z = n - 1 then 1 else 0
  -- 1. Reindex M = g * m'
  have hrew : ∀ (n1 n2 : Nat) (h : n1 = n2) (f1 : Fin n1 → Nat) (f2 : Fin n2 → Nat),
      (∀ i : Fin n1, f1 i = f2 ⟨i.val, h ▸ i.isLt⟩) → finSumNat n1 f1 = finSumNat n2 f2 := by
    intro n1 n2 h; subst h; intro f1 f2 h'; exact finSumNat_congr h'
  have h1 : finSumNat M (fun i => ind ((c * i.val) % M)) =
      finSumNat (g * m') (fun i => ind ((c * i.val) % M)) :=
    hrew M (g * m') hgm.symm _ _ (fun _ => rfl)
  change finSumNat M (fun i => ind ((c * i.val) % M)) = exactHitO1 n M c
  rw [h1, finSumNat_mul_split]
  -- 2. (c * (q * m' + r)) % M = g * ((c' * r) % m') (independent of q!)
  have hmod_step : ∀ (q : Fin g) (r : Fin m'),
      (c * (q.val * m' + r.val)) % M = g * ((c' * r.val) % m') := by
    intro q r
    have hmul : c * (q.val * m' + r.val) = g * (c' * r.val) + (c' * q.val) * M := by
      rw [← hgc, ← hgm]; grind
    rw [hmul, Nat.add_mul_mod_self_right, ← hgm, Nat.mul_mod_mul_left]
  have hinner_q : ∀ q : Fin g,
      finSumNat m' (fun r => ind ((c * (q.val * m' + r.val)) % M)) =
      finSumNat m' (fun r => ind (g * ((c' * r.val) % m'))) := by
    intro q; apply finSumNat_congr; intro r; rw [hmod_step q r]
  rw [finSumNat_congr hinner_q, finSumNat_const]
  -- 3. Bijection r ↦ (c' * r) % m' on Fin m'
  obtain ⟨inv, _hinv_lt, hinv⟩ := coprime_mod_inv hm'_pos hcop
  let σ : Fin m' → Fin m' := fun r => ⟨(c' * r.val) % m', Nat.mod_lt _ hm'_pos⟩
  let τ : Fin m' → Fin m' := fun r => ⟨(inv * r.val) % m', Nat.mod_lt _ hm'_pos⟩
  have hστ : ∀ r : Fin m', σ (τ r) = r := by
    intro r; apply Fin.ext; dsimp only [σ, τ]
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_mod, hinv, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt r.isLt]
  have hτσ : ∀ r : Fin m', τ (σ r) = r := by
    intro r; apply Fin.ext; dsimp only [σ, τ]
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_comm inv c', Nat.mul_mod, hinv, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt r.isLt]
  have hbij : finSumNat m' (fun r : Fin m' => ind (g * ((c' * r.val) % m'))) =
      finSumNat m' (fun r : Fin m' => ind (g * r.val)) :=
    finSumNat_bijective σ τ hστ hτσ (fun r => ind (g * r.val))
  rw [hbij]
  -- 4. Split indicator into two disjoint intervals r < kLo and r ≥ kHi inside Fin m'
  let ng := n * g
  have hng_pos : 0 < ng := Nat.mul_pos (by omega) hg_pos
  let kLo := (3 * M - 1) / ng + 1
  let kHi := ((n - 1) * M + ng - 1) / ng
  have hlo_iff : ∀ r : Fin m', n * (g * r.val) / M < 3 ↔ r.val < kLo := by
    intro r
    have hdiv_lt : n * (g * r.val) / M < 3 ↔ n * (g * r.val) < 3 * M := by
      constructor
      · intro h
        have hq := Nat.div_add_mod (n * (g * r.val)) M
        have hm := Nat.mod_lt (n * (g * r.val)) hM
        have : M * (n * (g * r.val) / M) ≤ M * 2 := Nat.mul_le_mul_left M (by omega)
        omega
      · intro h; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M 3]; exact h)
    rw [hdiv_lt]
    have hassoc : n * (g * r.val) = ng * r.val := by dsimp only [ng]; rw [Nat.mul_assoc]
    rw [hassoc]
    dsimp only [kLo]
    have hle_iff : r.val ≤ (3 * M - 1) / ng ↔ ng * r.val ≤ 3 * M - 1 := by
      rw [Nat.le_div_iff_mul_le hng_pos, Nat.mul_comm]
    constructor <;> intro h <;> (have := hle_iff; omega)
  have hhi_iff : ∀ r : Fin m', n * (g * r.val) / M = n - 1 ↔ kHi ≤ r.val := by
    intro r
    have hupper : n * (g * r.val) < n * M := by
      rw [← hgm]; exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left r.isLt hg_pos) (by omega)
    have hdiv_lt_n : n * (g * r.val) / M < n :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact hupper)
    have hge_iff : n - 1 ≤ n * (g * r.val) / M ↔ (n - 1) * M ≤ n * (g * r.val) := by
      rw [Nat.le_div_iff_mul_le hM]
    have hassoc : n * (g * r.val) = ng * r.val := by dsimp only [ng]; rw [Nat.mul_assoc]
    dsimp only [kHi]
    have hceil : ((n - 1) * M + ng - 1) / ng ≤ r.val ↔ (n - 1) * M ≤ ng * r.val := by
      constructor
      · intro h
        have h1 : ng * (((n - 1) * M + ng - 1) / ng) ≤ ng * r.val := Nat.mul_le_mul_left ng h
        have hq := Nat.div_add_mod ((n - 1) * M + ng - 1) ng
        have hm := Nat.mod_lt ((n - 1) * M + ng - 1) hng_pos
        omega
      · intro h
        have h1 : ((n - 1) * M + ng - 1) < (r.val + 1) * ng := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm r.val ng]; omega
        have h2 : ((n - 1) * M + ng - 1) / ng < r.val + 1 :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm ng (r.val + 1)]; exact h1)
        omega
    rw [hassoc] at hge_iff hdiv_lt_n ⊢
    constructor <;> intro h <;> (have := hge_iff; have := hceil; omega)
  have hlo_lt_hi : kLo ≤ kHi := by
    dsimp only [kLo, kHi]
    have hcmp : (3 * M - 1) + ng ≤ (n - 1) * M + ng - 1 := by
      have h3 : 3 * M < (n - 1) * M := Nat.mul_lt_mul_of_pos_right (by omega) hM
      omega
    have h1 : (3 * M - 1) / ng + 1 = ((3 * M - 1) + ng) / ng := by
      rw [Nat.add_div_right _ hng_pos]
    rw [h1]
    exact Nat.div_le_div_right hcmp
  have hhi_le_m' : kHi ≤ m' := by
    dsimp only [kHi]
    have h1 : (n - 1) * M + ng - 1 < (m' + 1) * ng := by
      have hmn : m' * ng = n * M := by dsimp only [ng]; rw [← hgm]; grind
      have hsub : (n - 1) * M + M = n * M := by rw [show (n - 1) * M + M = (n - 1 + 1) * M by rw [Nat.add_mul, Nat.one_mul], Nat.sub_add_cancel (by omega)]
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : ((n - 1) * M + ng - 1) / ng < m' + 1 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm ng (m' + 1)]; exact h1)
    omega
  have hlo_le_m' : kLo ≤ m' := Nat.le_trans hlo_lt_hi hhi_le_m'
  have hsplit_ind : finSumNat m' (fun r : Fin m' => ind (g * r.val)) =
      finSumNat m' (fun r : Fin m' => if r.val < kLo then 1 else 0) +
      finSumNat m' (fun r : Fin m' => if kHi ≤ r.val then 1 else 0) := by
    rw [← finSumNat_add]; apply finSumNat_congr; intro r
    dsimp only [ind]
    by_cases hl : r.val < kLo
    · have hh : ¬ (kHi ≤ r.val) := by omega
      have h1 : n * (g * r.val) / M < 3 := (hlo_iff r).mpr hl
      simp [hl, hh, h1]
    · by_cases hh : kHi ≤ r.val
      · have h2 : n * (g * r.val) / M = n - 1 := (hhi_iff r).mpr hh
        simp [hl, hh, h2]
      · have h1 : ¬ (n * (g * r.val) / M < 3) := fun h => hl ((hlo_iff r).mp h)
        have h2 : ¬ (n * (g * r.val) / M = n - 1) := fun h => hh ((hhi_iff r).mp h)
        simp [hl, hh, h1, h2]
  rw [hsplit_ind, finSumNat_count_lt hlo_le_m', finSumNat_count_ge hhi_le_m']
  rfl

/-! ### Section 5: Cyclic Quotient Packing Core & Unified `1 (mod 4)` + Shifted Baumert `3 (mod 4)` Bridge -/

private def Close (n r a b : Nat) : Prop :=
  (a ≤ b ∧ b - a ≤ r) ∨ (b ≤ a ∧ a - b ≤ r) ∨
  (a ≤ b ∧ a + n - b ≤ r) ∨ (b ≤ a ∧ b + n - a ≤ r)

private theorem close_symm {n r a b : Nat} (h : Close n r a b) : Close n r b a := by
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr (Or.inr h3))
  · exact Or.inr (Or.inr (Or.inl h4))

private theorem cycleNear_implies_close {n : Nat} (a b : Fin n) (h : CycleNear n a b) :
    Close n 1 a.val b.val := by
  have ha := a.isLt; have hb := b.isLt
  rcases h with h1 | h2 | h3
  · exact Or.inl ⟨by omega, by omega⟩
  · by_cases hlt : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at h2; exact Or.inl ⟨by omega, by omega⟩
    · have h0 : a.val + 1 = n := by omega
      rw [h0, Nat.mod_self] at h2; exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · by_cases hlt : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at h3; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · have h0 : b.val + 1 = n := by omega
      rw [h0, Nat.mod_self] at h3; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))

private theorem rounded_apart_gen {n M r x s : Nat} (hn : 2 * r + 3 ≤ n) (hM : 0 < M)
    (hx : x < M) (hs : s < M) (hw1 : (r + 1) * M ≤ n * s) (hw2 : n * s ≤ (n - (r + 1)) * M) :
    ¬ Close n r (n * x / M) (n * ((x + s) % M) / M) := by
  have ha_lo := Nat.div_mul_le_self (n * x) M
  have ha_hi : n * x < (n * x / M + 1) * M := by
    have := Nat.div_add_mod (n * x) M; have := Nat.mod_lt (n * x) hM
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * x / M) M]; omega
  have hb_lo := Nat.div_mul_le_self (n * ((x + s) % M)) M
  have hb_hi : n * ((x + s) % M) < (n * ((x + s) % M) / M + 1) * M := by
    have := Nat.div_add_mod (n * ((x + s) % M)) M; have := Nat.mod_lt (n * ((x + s) % M)) hM
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * ((x + s) % M) / M) M]; omega
  generalize n * x / M = a at ha_lo ha_hi ⊢
  generalize n * ((x + s) % M) / M = b at hb_lo hb_hi ⊢
  unfold Close
  by_cases hwrap : x + s < M
  · rw [Nat.mod_eq_of_lt hwrap, Nat.mul_add] at hb_lo hb_hi
    have h_ab : a + (r + 1) ≤ b := by
      cases Nat.lt_or_ge b (a + (r + 1)) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1) * M ≤ (a + (r + 1)) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (a + (r + 1)) * M = a * M + (r + 1) * M := Nat.add_mul a (r + 1) M; omega
    have h_ba : b + (r + 1) ≤ a + n := by
      cases Nat.lt_or_ge (a + n) (b + (r + 1)) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + n - r) * M ≤ b * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (a + n - r) * M = (a + 1) * M + (n - (r + 1)) * M := by rw [← Nat.add_mul]; congr 1; omega
        omega
    omega
  · have hmod : (x + s) % M = x + s - M := by
      calc (x + s) % M = ((x + s - M) + M) % M := congrArg (· % M) (by omega)
        _ = (x + s - M) % M := Nat.add_mod_right _ M
        _ = x + s - M := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hb_lo hb_hi
    have hdist : n * (x + s - M) + n * M = n * x + n * s := by
      rw [← Nat.mul_add, show (x + s - M) + M = x + s by omega, Nat.mul_add]
    have h_ba : b + (r + 1) ≤ a := by
      cases Nat.lt_or_ge a (b + (r + 1)) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + 1) * M + (n - (r + 1)) * M = (a + n - r) * M := by rw [← Nat.add_mul]; congr 1; omega
        have h2 : (a + n - r) * M ≤ (b + n) * M := Nat.mul_le_mul_right M (by omega)
        have h3 : (b + n) * M = b * M + n * M := Nat.add_mul b n M; omega
    have h_ab : a + (r + 1) ≤ b + n := by
      cases Nat.lt_or_ge (b + n) (a + (r + 1)) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1 + n) * M ≤ (a + (r + 1)) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (b + 1 + n) * M = (b + 1) * M + n * M := Nat.add_mul (b + 1) n M
        have h3 : (a + (r + 1)) * M = a * M + (r + 1) * M := Nat.add_mul a (r + 1) M; omega
    omega

private theorem close_iff_signed {n r a b : Nat} (ha : a < n) (hb : b < n) :
    Close n r a b ↔
    ∃ d : Int, - (r : Int) ≤ d ∧ d ≤ (r : Int) ∧
      ((a : Int) - (b : Int) = d ∨ (a : Int) - (b : Int) = d + (n : Int) ∨ (a : Int) - (b : Int) = d - (n : Int)) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨(a : Int) - (b : Int), by omega, by omega, Or.inl rfl⟩
    · exact ⟨(a : Int) - (b : Int), by omega, by omega, Or.inl rfl⟩
    · exact ⟨(a : Int) + (n : Int) - (b : Int), by omega, by omega, Or.inr (Or.inr (by omega))⟩
    · exact ⟨(a : Int) - (b : Int) - (n : Int), by omega, by omega, Or.inr (Or.inl (by omega))⟩
  · rintro ⟨d, hd1, hd2, h1 | h2 | h3⟩
    · by_cases hab : a ≤ b
      · exact Or.inl ⟨hab, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · by_cases hba : b ≤ a
      · exact Or.inr (Or.inr (Or.inr ⟨hba, by omega⟩))
      · exact Or.inl ⟨by omega, by omega⟩
    · by_cases hab : a ≤ b
      · exact Or.inr (Or.inr (Or.inl ⟨hab, by omega⟩))
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

private theorem syndrome_close_and_unique {n a1 a2 t1 t2 : Nat} (hn : 9 ≤ n)
    (ha1 : a1 < n) (ha2 : a2 < n) (ht1 : t1 < n) (ht2 : t2 < n)
    (hc0 : Close n 1 a1 a2)
    (hc1 : Close n 1 ((2 * a1 + t1) % n) ((2 * a2 + t2) % n)) :
    Close n 3 t1 t2 ∧ (t1 = t2 → a1 = a2) := by
  obtain ⟨da, hda1, hda2, hda⟩ := (close_iff_signed ha1 ha2).mp hc0
  obtain ⟨ds, hds1, hds2, hds⟩ := (close_iff_signed (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))).mp hc1
  let s1 := (2 * a1 + t1) % n; let s2 := (2 * a2 + t2) % n
  have hq1 : ((2 * a1 + t1 : Nat) : Int) = (s1 : Int) + (n : Int) * (((2 * a1 + t1) / n : Nat) : Int) := by
    have := Nat.div_add_mod (2 * a1 + t1) n; dsimp only [s1]; omega
  have hq2 : ((2 * a2 + t2 : Nat) : Int) = (s2 : Int) + (n : Int) * (((2 * a2 + t2) / n : Nat) : Int) := by
    have := Nat.div_add_mod (2 * a2 + t2) n; dsimp only [s2]; omega
  have hka : ∃ ka : Int, (a1 : Int) - (a2 : Int) = da + ka * (n : Int) := by
    rcases hda with h | h | h
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  have hks : ∃ ks : Int, (s1 : Int) - (s2 : Int) = ds + ks * (n : Int) := by
    rcases hds with h | h | h
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  obtain ⟨ka, hka⟩ := hka; obtain ⟨ks, hks⟩ := hks
  let K : Int := ks + (((2 * a1 + t1) / n : Nat) : Int) - (((2 * a2 + t2) / n : Nat) : Int) - 2 * ka
  have hdiff : (t1 : Int) - (t2 : Int) = (ds - 2 * da) + K * (n : Int) := by
    dsimp only [K]; simp only [Int.natCast_add, Int.natCast_mul] at hq1 hq2; grind
  have hdt1 : -(3 : Int) ≤ ds - 2 * da := by omega
  have hdt2 : ds - 2 * da ≤ (3 : Int) := by omega
  have hKrange : K = -1 ∨ K = 0 ∨ K = 1 := by
    have hlo : -((n : Int) - 1) ≤ (t1 : Int) - (t2 : Int) := by omega
    have hhi : (t1 : Int) - (t2 : Int) ≤ (n : Int) - 1 := by omega
    have hnI : (9 : Int) ≤ (n : Int) := by omega
    by_cases hK2 : 2 ≤ K
    · have : 2 * (n : Int) ≤ K * (n : Int) := Int.mul_le_mul_of_nonneg_right hK2 (by omega)
      omega
    · by_cases hKm2 : K ≤ -2
      · have : K * (n : Int) ≤ (-2) * (n : Int) := Int.mul_le_mul_of_nonneg_right hKm2 (by omega)
        omega
      · omega
  refine ⟨(close_iff_signed ht1 ht2).mpr ⟨ds - 2 * da, hdt1, hdt2, ?_⟩, ?_⟩
  · rcases hKrange with h | h | h <;> rw [h] at hdiff
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · intro hteq
    subst hteq
    rw [Int.sub_self] at hdiff
    have hK0 : K = 0 := by rcases hKrange with h | h | h <;> (rw [h] at hdiff; omega)
    rw [hK0, Int.zero_mul, Int.add_zero] at hdiff
    have hda0 : da = 0 := by omega
    rw [hda0, Int.zero_add] at hka
    have hka0 : ka = 0 := by
      have hnI : (9 : Int) ≤ (n : Int) := by omega
      by_cases h1 : 1 ≤ ka
      · have := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ n); omega
      · by_cases h2 : ka ≤ -1
        · have := Int.mul_le_mul_of_nonneg_right h2 (by omega : (0 : Int) ≤ n); omega
        · omega
    rw [hka0, Int.zero_mul] at hka; omega

/-- A residue `s < M` is `Wide n M s` iff `4M ≤ n·s ≤ (n - 4)M`. -/
def Wide (n M s : Nat) : Prop := 4 * M ≤ n * s ∧ n * s ≤ (n - 4) * M

/-- A 4-tuple of multipliers `c : Fin 4 → Nat` is a `D = 8` cyclic-quotient cover for `(n, M)`. -/
def IsCyclicQuotientCover (n M : Nat) (c : Fin 4 → Nat) : Prop :=
  ∀ d : Fin M, d.val ≠ 0 → ∃ k : Fin 4, Wide n M ((c k * d.val) % M)

private theorem wide_neg_symm {n M c d : Nat} (hn : 9 ≤ n) (hM : 0 < M) (hd : d < M)
    (hw : Wide n M ((c * d) % M)) : Wide n M ((c * (M - d)) % M) := by
  let s := (c * d) % M
  have hs_pos : 0 < s := by
    unfold Wide at hw; by_cases h0 : s = 0
    · dsimp only [s] at h0; rw [h0, Nat.mul_zero] at hw; omega
    · omega
  have hs_lt : s < M := Nat.mod_lt _ hM
  have hmod_neg : (c * (M - d)) % M = M - s := by
    have hsum : c * (M - d) + c * d = c * M := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hq := Nat.div_add_mod (c * d) M
    have hdiv_lt : c * d / M < c := by
      cases Nat.lt_or_ge (c * d / M) c with
      | inl h => exact h
      | inr h =>
        exfalso
        have h1 : c * M ≤ (c * d / M) * M := Nat.mul_le_mul_right M h
        have h2 : M * (c * d / M) = (c * d / M) * M := Nat.mul_comm M _
        have h3 : c * d ≤ c * M := Nat.mul_le_mul_left c (by omega)
        omega
    have h1 : (c - c * d / M - 1) * M + M + M * (c * d / M) = c * M := by
      have ha : (c - c * d / M - 1) * M + M = (c - c * d / M) * M := by
        rw [show (c - c * d / M - 1) * M + M = ((c - c * d / M - 1) + 1) * M by rw [Nat.add_mul, Nat.one_mul],
            show (c - c * d / M - 1) + 1 = c - c * d / M by omega]
      rw [ha, Nat.mul_comm M (c * d / M), ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hrew : c * (M - d) = (M - s) + (c - c * d / M - 1) * M := by dsimp only [s] at hq ⊢; omega
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod_neg]; unfold Wide at hw ⊢
  change 4 * M ≤ n * s ∧ n * s ≤ (n - 4) * M at hw
  have hns : n * (M - s) + n * s = n * M := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have h4 : 4 * M + (n - 4) * M = n * M := by rw [← Nat.add_mul, show 4 + (n - 4) = n by omega]
  omega

/-- Explicit `D = 8` cyclic-quotient codeword map `Fin (M * n^4) → (Fin 8 → Fin n)`. -/
def cyclicQuotientEnc (n M : Nat) (hn : 0 < n) (_hM : 0 < M) (c : Fin 4 → Nat) :
    Fin (M * n ^ 4) → (Fin 8 → Fin n) := fun m j =>
  let seed := m.val / n ^ 4
  let k : Fin 4 := ⟨j.val / 2, by have := j.isLt; omega⟩
  let digit := (m.val / n ^ k.val) % n
  let tag := n * ((c k * seed) % M) / M
  if j.val % 2 = 0 then ⟨digit, Nat.mod_lt _ hn⟩
  else ⟨(2 * digit + tag) % n, Nat.mod_lt _ hn⟩

theorem cyclicQuotientEnc_indep {n M : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (c : Fin 4 → Nat) (hcov : IsCyclicQuotientCover n M c) :
    ∀ m1 m2 : Fin (M * n ^ 4), m1 ≠ m2 →
      ¬ (∀ j : Fin 8, CycleNear n (cyclicQuotientEnc n M (by omega) hM c m1 j)
                                  (cyclicQuotientEnc n M (by omega) hM c m2 j)) := by
  have hn_pos : 0 < n := by omega
  let tag : Nat → Fin 4 → Nat := fun i k => n * ((c k * i) % M) / M
  have htag_lt : ∀ i k, tag i k < n := fun i k =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM) hn_pos)
  let seed : Fin (M * n ^ 4) → Nat := fun m => m.val / n ^ 4
  let digit : Fin (M * n ^ 4) → Fin 4 → Nat := fun m k => (m.val / n ^ k.val) % n
  intro m1 m2 hne hall
  have hseed1 : seed m1 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m1.isLt (Nat.mul_comm M (n ^ 4)))
  have hseed2 : seed m2 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m2.isLt (Nat.mul_comm M (n ^ 4)))
  have hblock : ∀ k : Fin 4,
      Close n 3 (tag (seed m1) k) (tag (seed m2) k) ∧
      (tag (seed m1) k = tag (seed m2) k → digit m1 k = digit m2 k) := by
    intro k; have hk := k.isLt
    have hc0 := cycleNear_implies_close _ _ (hall ⟨2 * k.val, by omega⟩)
    have hc1 := cycleNear_implies_close _ _ (hall ⟨2 * k.val + 1, by omega⟩)
    dsimp only [cyclicQuotientEnc] at hc0 hc1
    have hev : (2 * k.val) % 2 = 0 := by omega
    have hod : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
    have hk0 : (2 * k.val) / 2 = k.val := by omega
    have hk1 : (2 * k.val + 1) / 2 = k.val := by omega
    have hd1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin 4) = k := Fin.ext hk1
    simp only [hev, ↓reduceIte, hod] at hc0 hc1
    rw [hk0] at hc0
    rw [hd1, hk1] at hc1
    exact syndrome_close_and_unique hn (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos)
      (htag_lt _ k) (htag_lt _ k) hc0 hc1
  by_cases hseq : seed m1 = seed m2
  · have hd0 := (hblock ⟨0, by decide⟩).2 (by rw [hseq])
    have hd1 := (hblock ⟨1, by decide⟩).2 (by rw [hseq])
    have hd2 := (hblock ⟨2, by decide⟩).2 (by rw [hseq])
    have hd3 := (hblock ⟨3, by decide⟩).2 (by rw [hseq])
    dsimp only [digit, seed] at hd0 hd1 hd2 hd3 hseq
    simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at hd0 hd1
    have hexp : ∀ x : Nat,
        x = (x % n) + n * ((x / n % n) + n * ((x / n ^ 2 % n) + n * ((x / n ^ 3 % n) + n * (x / n ^ 4)))) := by
      intro x
      have e2 : x / n ^ 2 = x / n / n := by rw [Nat.pow_two, Nat.div_div_eq_div_mul]
      have e3 : x / n ^ 3 = x / n / n / n := by rw [show n ^ 3 = n ^ 2 * n from rfl, ← Nat.div_div_eq_div_mul, e2]
      have e4 : x / n ^ 4 = x / n / n / n / n := by rw [show n ^ 4 = n ^ 3 * n from rfl, ← Nat.div_div_eq_div_mul, e3]
      rw [e2, e3, e4]
      have h4 : (x / n / n / n % n) + n * (x / n / n / n / n) = x / n / n / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h3 : (x / n / n % n) + n * (x / n / n / n) = x / n / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h2 : (x / n % n) + n * (x / n / n) = x / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h1 : (x % n) + n * (x / n) = x := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      rw [h4, h3, h2, h1]
    exact hne (Fin.ext (by rw [hexp m1.val, hexp m2.val, hd0, hd1, hd2, hd3, hseq]))
  · have hsep : ∀ i j : Nat, i < j → j < M → ∃ k : Fin 4, ¬ Close n 3 (tag i k) (tag j k) := by
      intro i j hij hjM
      obtain ⟨k, hk⟩ := hcov ⟨j - i, by omega⟩ (by dsimp only; omega)
      refine ⟨k, ?_⟩
      have hadd : (c k * j) % M = ((c k * i) % M + (c k * (j - i)) % M) % M := by
        calc (c k * j) % M = (c k * (i + (j - i))) % M := by congr 2; omega
          _ = ((c k * i) % M + (c k * (j - i)) % M) % M := by rw [Nat.mul_add, Nat.add_mod]
      dsimp only [tag]; rw [hadd]
      exact rounded_apart_gen (r := 3) (by omega) hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hk.1 hk.2
    rcases Nat.lt_trichotomy (seed m1) (seed m2) with hlt | heq | hgt
    · obtain ⟨k, hnot⟩ := hsep (seed m1) (seed m2) hlt hseed2; exact hnot (hblock k).1
    · exact hseq heq
    · obtain ⟨k, hnot⟩ := hsep (seed m2) (seed m1) hgt hseed1; exact hnot (close_symm (hblock k).1)

/-- **CROWN THEOREM 2C — EXACT `O(1)` SHIFTED BAUMERT CYCLIC-QUOTIENT LIFT FOR `C_{2h+3}^{⊠8}`:**
    Given ANY odd `n = 2h + 1 ≥ 9` and ANY `D = 8` cyclic-quotient cover `(M, c)` on `C_n`,
    applying the Shifted Baumert Strong-Product Lift with alternating shifts `(0, 1, 0, 1, 0, 1, 0, 1)`
    produces an EXPLICIT independent set in `C_{n+2}^{⊠8}` of size at least
      `M · (n + 4)^4 + (exactHitO1 n M (c 0) + exactHitO1 n M (c 1) + exactHitO1 n M (c 2) + exactHitO1 n M (c 3)) · (n + 4)^3`! -/
theorem shifted_baumert_cyclic_quotient_d8_lb {h M : Nat} (hh : 4 ≤ h) (hM : 0 < M)
    (c : Fin 4 → Nat) (hcov : IsCyclicQuotientCover (2 * h + 1) M c) :
    let n := 2 * h + 1
    let Hsum := exactHitO1 n M (c ⟨0, by decide⟩) + exactHitO1 n M (c ⟨1, by decide⟩) +
                exactHitO1 n M (c ⟨2, by decide⟩) + exactHitO1 n M (c ⟨3, by decide⟩)
    HasCycleStrongPowIndep (n + 2) 8 (M * (n + 4) ^ 4 + Hsum * (n + 4) ^ 3) := by
  let n := 2 * h + 1
  have hn9 : 9 ≤ n := by omega
  have hn5 : 5 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  let s0 : Fin n := ⟨0, hn_pos⟩
  let s1 : Fin n := ⟨1, by omega⟩
  let shifts : Fin 8 → Fin n := fun j => if j.val % 2 = 0 then s0 else s1
  let enc := cyclicQuotientEnc n M hn_pos hM c
  have hlift := shifted_baumert_strong_product_lift_indep hn5 shifts enc
    (cyclicQuotientEnc_indep hn9 hM c hcov)
  apply hasCycleStrongPowIndep_le _ hlift
  -- Factor the sum over Fin (M * n^4) into seed i ∈ Fin M and four independent digits u0, u1, u2, u3 ∈ Fin n!
  let pairW : Fin M → Fin 4 → Fin n → Nat := fun i k u =>
    let z := n * ((c k * i.val) % M) / M
    baumertWeight n s0 u * baumertWeight n s1 ⟨(2 * u.val + z) % n, Nat.mod_lt _ hn_pos⟩
  let fullW : Fin (M * n ^ 4) → Nat := fun m =>
    finProdNat 8 (fun t => baumertWeight n (shifts t) (enc m t))
  have hfull_eq : ∀ m : Fin (M * n ^ 4),
      let i : Fin M := ⟨m.val / n ^ 4, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m.isLt (Nat.mul_comm M (n ^ 4)))⟩
      let u0 : Fin n := ⟨m.val % n, Nat.mod_lt _ hn_pos⟩
      let u1 : Fin n := ⟨(m.val / n) % n, Nat.mod_lt _ hn_pos⟩
      let u2 : Fin n := ⟨(m.val / n ^ 2) % n, Nat.mod_lt _ hn_pos⟩
      let u3 : Fin n := ⟨(m.val / n ^ 3) % n, Nat.mod_lt _ hn_pos⟩
      fullW m = pairW i ⟨0, by decide⟩ u0 * pairW i ⟨1, by decide⟩ u1 *
                pairW i ⟨2, by decide⟩ u2 * pairW i ⟨3, by decide⟩ u3 := by
    intro m
    have hfin8 : ∀ g : Fin 8 → Nat,
        finProdNat 8 g =
          (g ⟨0, by decide⟩ * g ⟨1, by decide⟩) *
          (g ⟨2, by decide⟩ * g ⟨3, by decide⟩) *
          (g ⟨4, by decide⟩ * g ⟨5, by decide⟩) *
          (g ⟨6, by decide⟩ * g ⟨7, by decide⟩) := by
      intro g
      simp only [finProdNat, Fin.castSucc, Fin.castAdd, Fin.castLE, Nat.one_mul]
      simp only [Nat.mul_assoc]
    dsimp only [fullW]
    rw [hfin8]
    have hpair_eval : ∀ (k : Fin 4) (u : Fin n),
        u.val = (m.val / n ^ k.val) % n →
        baumertWeight n (shifts ⟨2 * k.val, by have := k.isLt; omega⟩)
          (enc m ⟨2 * k.val, by have := k.isLt; omega⟩) *
        baumertWeight n (shifts ⟨2 * k.val + 1, by have := k.isLt; omega⟩)
          (enc m ⟨2 * k.val + 1, by have := k.isLt; omega⟩) =
        pairW ⟨m.val / n ^ 4, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m.isLt (Nat.mul_comm M (n ^ 4)))⟩ k u := by
      intro k u hu
      dsimp only [shifts, enc, cyclicQuotientEnc, pairW]
      have hev : (2 * k.val) % 2 = 0 := by omega
      have hod : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
      have hk0 : (2 * k.val) / 2 = k.val := by omega
      have hk1 : (2 * k.val + 1) / 2 = k.val := by omega
      have hd1 : (⟨(2 * k.val + 1) / 2, by have := k.isLt; omega⟩ : Fin 4) = k := Fin.ext hk1
      simp only [hev, hod, ↓reduceIte]
      congr 1
      · congr 1; apply Fin.ext; dsimp only; rw [hk0, hu]
      · congr 1; apply Fin.ext; dsimp only; rw [hd1, hk1, hu]
    have hp0 := hpair_eval ⟨0, by decide⟩ ⟨m.val % n, Nat.mod_lt _ hn_pos⟩ (by dsimp only; rw [Nat.pow_zero, Nat.div_one])
    have hp1 := hpair_eval ⟨1, by decide⟩ ⟨m.val / n % n, Nat.mod_lt _ hn_pos⟩ (by dsimp only; rw [Nat.pow_one])
    have hp2 := hpair_eval ⟨2, by decide⟩ ⟨m.val / n ^ 2 % n, Nat.mod_lt _ hn_pos⟩ rfl
    have hp3 := hpair_eval ⟨3, by decide⟩ ⟨m.val / n ^ 3 % n, Nat.mod_lt _ hn_pos⟩ rfl
    dsimp only at hp0 hp1 hp2 hp3
    rw [hp0, hp1, hp2, hp3]
  -- Split Fin (M * n^4) recursively into Fin M × Fin n × Fin n × Fin n × Fin n!
  have hsum_factor : ∀ (seedW : Fin M → Fin 4 → Nat),
      (∀ i k, finSumNat n (pairW i k) = seedW i k) →
      finSumNat (M * n ^ 4) fullW =
        finSumNat M (fun i => seedW i ⟨0, by decide⟩ * seedW i ⟨1, by decide⟩ *
                              seedW i ⟨2, by decide⟩ * seedW i ⟨3, by decide⟩) := by
    intro seedW hsw
    have hsplit4 : M * n ^ 4 = (((M * n) * n) * n) * n := by grind
    have hrew : ∀ (a b : Nat) (h : a = b) (f1 : Fin a → Nat) (f2 : Fin b → Nat),
        (∀ x : Fin a, f1 x = f2 ⟨x.val, h ▸ x.isLt⟩) → finSumNat a f1 = finSumNat b f2 := by
      intro a b h; subst h; intro f1 f2 hf; exact finSumNat_congr hf
    rw [hrew (M * n ^ 4) ((((M * n) * n) * n) * n) hsplit4 fullW
        (fun x => fullW ⟨x.val, hsplit4.symm ▸ x.isLt⟩) (fun _ => rfl)]
    rw [finSumNat_mul_split, finSumNat_mul_split, finSumNat_mul_split, finSumNat_mul_split]
    apply finSumNat_congr; intro i
    -- Compute coordinates of (((i * n + u3) * n + u2) * n + u1) * n + u0!
    have hpack_lt : ∀ (i : Fin M) (u3 u2 u1 u0 : Fin n),
        (((i.val * n + u3.val) * n + u2.val) * n + u1.val) * n + u0.val < M * n ^ 4 := by
      intro i u3 u2 u1 u0
      have hi := i.isLt; have h3 := u3.isLt; have h2 := u2.isLt; have h1 := u1.isLt; have h0 := u0.isLt
      have h3' : i.val * n + u3.val < M * n := by
        have := Nat.mul_le_mul_right n hi; rw [Nat.succ_mul] at this; omega
      have h2' : (i.val * n + u3.val) * n + u2.val < M * n * n := by
        have := Nat.mul_le_mul_right n h3'; rw [Nat.succ_mul] at this; omega
      have h1' : ((i.val * n + u3.val) * n + u2.val) * n + u1.val < M * n * n * n := by
        have := Nat.mul_le_mul_right n h2'; rw [Nat.succ_mul] at this; omega
      have h0' : (((i.val * n + u3.val) * n + u2.val) * n + u1.val) * n + u0.val < M * n * n * n * n := by
        have := Nat.mul_le_mul_right n h1'; rw [Nat.succ_mul] at this; omega
      rw [hsplit4]; exact h0'
    have hstep3 : ∀ u3 : Fin n,
        finSumNat n (fun u2 => finSumNat n (fun u1 => finSumNat n (fun u0 =>
          fullW ⟨((((i.val * n + u3.val) * n + u2.val) * n + u1.val) * n + u0.val),
                 hpack_lt i u3 u2 u1 u0⟩))) =
        seedW i ⟨0, by decide⟩ * seedW i ⟨1, by decide⟩ * seedW i ⟨2, by decide⟩ * pairW i ⟨3, by decide⟩ u3 := by
      intro u3
      have hstep2 : ∀ u2 : Fin n,
          finSumNat n (fun u1 => finSumNat n (fun u0 =>
            fullW ⟨((((i.val * n + u3.val) * n + u2.val) * n + u1.val) * n + u0.val),
                   hpack_lt i u3 u2 u1 u0⟩)) =
          seedW i ⟨0, by decide⟩ * seedW i ⟨1, by decide⟩ *
          pairW i ⟨2, by decide⟩ u2 * pairW i ⟨3, by decide⟩ u3 := by
        intro u2
        have hstep1 : ∀ u1 : Fin n,
            finSumNat n (fun u0 =>
              fullW ⟨((((i.val * n + u3.val) * n + u2.val) * n + u1.val) * n + u0.val),
                     hpack_lt i u3 u2 u1 u0⟩) =
            seedW i ⟨0, by decide⟩ * pairW i ⟨1, by decide⟩ u1 *
            pairW i ⟨2, by decide⟩ u2 * pairW i ⟨3, by decide⟩ u3 := by
          intro u1
          have hcongr0 : ∀ u0 : Fin n,
              fullW ⟨((((i.val * n + u3.val) * n + u2.val) * n + u1.val) * n + u0.val),
                     hpack_lt i u3 u2 u1 u0⟩ =
              pairW i ⟨0, by decide⟩ u0 *
                (pairW i ⟨1, by decide⟩ u1 * pairW i ⟨2, by decide⟩ u2 * pairW i ⟨3, by decide⟩ u3) := by
            intro u0
            have hx := hfull_eq ⟨((((i.val * n + u3.val) * n + u2.val) * n + u1.val) * n + u0.val),
                                 hpack_lt i u3 u2 u1 u0⟩
            let X := (((i.val * n + u3.val) * n + u2.val) * n + u1.val) * n + u0.val
            have hx0 : X % n = u0.val := by
              dsimp only [X]; rw [Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt u0.isLt]
            have hd1 : X / n = ((i.val * n + u3.val) * n + u2.val) * n + u1.val := by
              dsimp only [X]; rw [Nat.mul_comm _ n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt u0.isLt, Nat.add_zero]
            have hx1 : (X / n) % n = u1.val := by
              rw [hd1, Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt u1.isLt]
            have hd2 : X / n ^ 2 = (i.val * n + u3.val) * n + u2.val := by
              rw [Nat.pow_two, ← Nat.div_div_eq_div_mul, hd1, Nat.mul_comm _ n, Nat.mul_add_div hn_pos,
                  Nat.div_eq_of_lt u1.isLt, Nat.add_zero]
            have hx2 : (X / n ^ 2) % n = u2.val := by
              rw [hd2, Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt u2.isLt]
            have hd3 : X / n ^ 3 = i.val * n + u3.val := by
              rw [show n ^ 3 = n ^ 2 * n from rfl, ← Nat.div_div_eq_div_mul, hd2, Nat.mul_comm _ n,
                  Nat.mul_add_div hn_pos, Nat.div_eq_of_lt u2.isLt, Nat.add_zero]
            have hx3 : (X / n ^ 3) % n = u3.val := by
              rw [hd3, Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt u3.isLt]
            have hd4 : X / n ^ 4 = i.val := by
              rw [show n ^ 4 = n ^ 3 * n from rfl, ← Nat.div_div_eq_div_mul, hd3, Nat.mul_comm _ n,
                  Nat.mul_add_div hn_pos, Nat.div_eq_of_lt u3.isLt, Nat.add_zero]
            have fi : (⟨X / n ^ 4, by rw [hd4]; exact i.isLt⟩ : Fin M) = i := Fin.ext hd4
            have f0 : (⟨X % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = u0 := Fin.ext hx0
            have f1 : (⟨(X / n) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = u1 := Fin.ext hx1
            have f2 : (⟨(X / n ^ 2) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = u2 := Fin.ext hx2
            have f3 : (⟨(X / n ^ 3) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = u3 := Fin.ext hx3
            dsimp only at hx
            rw [fi, f0, f1, f2, f3] at hx
            rw [hx]; grind
          rw [finSumNat_congr hcongr0, finSumNat_mul_right, hsw i ⟨0, by decide⟩]; grind
        rw [finSumNat_congr hstep1]
        have hcongr1 : ∀ u1 : Fin n,
            seedW i ⟨0, by decide⟩ * pairW i ⟨1, by decide⟩ u1 *
              pairW i ⟨2, by decide⟩ u2 * pairW i ⟨3, by decide⟩ u3 =
            pairW i ⟨1, by decide⟩ u1 *
              (seedW i ⟨0, by decide⟩ * pairW i ⟨2, by decide⟩ u2 * pairW i ⟨3, by decide⟩ u3) := by
          intro u1; grind
        rw [finSumNat_congr hcongr1, finSumNat_mul_right, hsw i ⟨1, by decide⟩]; grind
      rw [finSumNat_congr hstep2]
      have hcongr2 : ∀ u2 : Fin n,
          seedW i ⟨0, by decide⟩ * seedW i ⟨1, by decide⟩ *
            pairW i ⟨2, by decide⟩ u2 * pairW i ⟨3, by decide⟩ u3 =
          pairW i ⟨2, by decide⟩ u2 *
            (seedW i ⟨0, by decide⟩ * seedW i ⟨1, by decide⟩ * pairW i ⟨3, by decide⟩ u3) := by
        intro u2; grind
      rw [finSumNat_congr hcongr2, finSumNat_mul_right, hsw i ⟨2, by decide⟩]; grind
    rw [finSumNat_congr hstep3, finSumNat_mul_left, hsw i ⟨3, by decide⟩]
  let hInd : Fin M → Fin 4 → Nat := fun i k =>
    let z := n * ((c k * i.val) % M) / M
    if z < 3 ∨ z = n - 1 then 1 else 0
  let seedW : Fin M → Fin 4 → Nat := fun i k => (n + 4) + hInd i k
  have hsw : ∀ i k, finSumNat n (pairW i k) = seedW i k := by
    intro i k
    have hz : n * ((c k * i.val) % M) / M < n :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM) hn_pos)
    have hpb := shifted_pair_block_weight_exact hh hz
    dsimp only [pairW, seedW, hInd]
    rw [hpb]
    split <;> omega
  change M * (n + 4) ^ 4 + _ ≤ finSumNat (M * n ^ 4) fullW
  rw [hsum_factor seedW hsw]
  -- Pointwise lower bound: ∏_{k=0}^3 (B + h_k) ≥ B^4 + (h_0 + h_1 + h_2 + h_3) * B^3
  have hpt : ∀ i : Fin M,
      (n + 4) ^ 4 + (hInd i ⟨0, by decide⟩ + hInd i ⟨1, by decide⟩ +
                     hInd i ⟨2, by decide⟩ + hInd i ⟨3, by decide⟩) * (n + 4) ^ 3 ≤
      seedW i ⟨0, by decide⟩ * seedW i ⟨1, by decide⟩ *
      seedW i ⟨2, by decide⟩ * seedW i ⟨3, by decide⟩ := by
    intro i; dsimp only [seedW]; grind
  have hsum_le := finSumNat_le_finSumNat hpt
  rw [finSumNat_add, finSumNat_const, finSumNat_mul_right,
      finSumNat_add, finSumNat_add, finSumNat_add] at hsum_le
  have hH0 := gcd_hit_count_exact (c := c ⟨0, by decide⟩) hn9 hM
  have hH1 := gcd_hit_count_exact (c := c ⟨1, by decide⟩) hn9 hM
  have hH2 := gcd_hit_count_exact (c := c ⟨2, by decide⟩) hn9 hM
  have hH3 := gcd_hit_count_exact (c := c ⟨3, by decide⟩) hn9 hM
  dsimp only [hInd] at hsum_le
  rw [hH0, hH1, hH2, hH3] at hsum_le
  exact hsum_le

/-! ### Section 6: Unified All-`n ≡ 1 (mod 4)` (`n ≥ 17`) Cover & 100% ALL-ODD (`N ≥ 17`) Closure -/

private theorem wide_of_quotient {n M x k : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (hlo : (n * k + 4) * M ≤ n * x) (hhi : n * x ≤ (n * k + (n - 4)) * M) :
    Wide n M (x % M) := by
  have hn_pos : 0 < n := by omega
  have hx_lo : k * M ≤ x := by
    have h1 : n * (k * M) ≤ n * x := by
      have : n * (k * M) ≤ (n * k + 4) * M := by rw [Nat.add_mul, Nat.mul_assoc]; exact Nat.le_add_right _ _
      exact Nat.le_trans this hlo
    exact Nat.le_of_mul_le_mul_left h1 hn_pos
  have hx_hi : x < (k + 1) * M := by
    have h1 : n * x < n * ((k + 1) * M) := by
      have : (n * k + (n - 4)) * M < (n * k + n) * M :=
        Nat.mul_lt_mul_of_pos_right (by omega) hM
      have heq : (n * k + n) * M = n * ((k + 1) * M) := by grind
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hmod : x % M = x - k * M := by
    calc x % M = ((x - k * M) + k * M) % M := by congr 1; omega
      _ = (x - k * M) % M := Nat.add_mul_mod_self_right _ _ _
      _ = x - k * M := Nat.mod_eq_of_lt (by rw [Nat.add_mul, Nat.one_mul] at hx_hi; omega)
  rw [hmod]
  unfold Wide
  have hsub : n * (x - k * M) + n * k * M = n * x := by
    rw [Nat.mul_assoc, ← Nat.mul_add, Nat.sub_add_cancel hx_lo]
  rw [Nat.add_mul] at hlo hhi
  omega

private theorem mul_sub_le_of_add {a b c d : Nat} (hbc : c ≤ b)
    (h : d + a * c ≤ a * b) : d ≤ a * (b - c) := by
  have : a * (b - c) + a * c = a * b := by rw [← Nat.mul_add, Nat.sub_add_cancel hbc]
  omega

private theorem six_piece_cover
    (n q c2 c3 b M : Nat)
    (hn9 : 9 ≤ n) (hq2 : 2 ≤ q) (hq_lt_c2 : q < c2) (hc2_lt_qc2 : c2 < q * c2)
    (hb_lt : b + c2 ≤ q * c2) (hqc2_le_c3 : q * c2 ≤ c3)
    (hM_pos : 0 < M) (h4M_hi : 4 * M ≤ n * (q * c2))
    (hp1_hi : n * (c3 * (q - 1)) ≤ (n - 4) * M)
    (hp2_hi : n * (c2 * (c2 - q)) ≤ (n - 4) * M)
    (hp3_lo : (n * (q - 1) + 4) * M ≤ n * (c3 * (c2 - q + 1)))
    (hp3_hi : n * (c3 * (c2 - 1)) ≤ (n * (q - 1) + (n - 4)) * M)
    (hp5_lo : q * (n * (q - 1) + 4) ≤ c2 * (n - 4))
    (hp5_hi : n * (c2 * (q * c2 - 1 - b)) ≤ (n * (q - 1) + (n - 4)) * M)
    (hp6_lo : (n * (q * q - 1) + 4) * M ≤ n * (c3 * (q * c2 - b)))
    (hp6_hi : n * (c3 * (q * c2 - 1)) ≤ (n * (q * q - 1) + (n - 4)) * M) :
    IsCyclicQuotientCover n M (fun k => [1, q, c2, c3][k.val]!) := by
  let lim := q * c2 - 1
  have hlim_pos : 1 ≤ q * c2 := by omega
  have hsmall : ∀ d : Nat, 1 ≤ d → d ≤ lim →
      ∃ k : Fin 4, Wide n M (([1, q, c2, c3][k.val]! * d) % M) := by
    intro d hd1 hd_lim
    by_cases h1 : d < q
    · refine ⟨⟨3, by decide⟩, ?_⟩
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      apply wide_of_quotient (k := 0) hn9 hM_pos
      · simp only [Nat.mul_zero, Nat.zero_add]
        have h1' : n * (q * c2) ≤ n * c3 := Nat.mul_le_mul_left n hqc2_le_c3
        have h2' : n * c3 ≤ n * (c3 * d) := by
          have := Nat.mul_le_mul_left (n * c3) hd1; rw [Nat.mul_one] at this; grind
        omega
      · simp only [Nat.mul_zero, Nat.zero_add]
        exact Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c3 (by omega : d ≤ q - 1))) hp1_hi
    · by_cases h2 : d ≤ c2 - q
      · refine ⟨⟨2, by decide⟩, ?_⟩
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        apply wide_of_quotient (k := 0) hn9 hM_pos
        · simp only [Nat.mul_zero, Nat.zero_add]
          have : n * (q * c2) ≤ n * (c2 * d) := by
            have := Nat.mul_le_mul_left (n * c2) (by omega : q ≤ d); grind
          omega
        · simp only [Nat.mul_zero, Nat.zero_add]
          exact Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c2 h2)) hp2_hi
      · by_cases h3 : d < c2
        · refine ⟨⟨3, by decide⟩, ?_⟩
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          apply wide_of_quotient (k := q - 1) hn9 hM_pos
          · exact Nat.le_trans hp3_lo (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c3 (by omega)))
          · exact Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c3 (by omega))) hp3_hi
        · by_cases h4 : n * (q * d) ≤ (n - 4) * M
          · refine ⟨⟨1, by decide⟩, ?_⟩
            simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
            apply wide_of_quotient (k := 0) hn9 hM_pos
            · simp only [Nat.mul_zero, Nat.zero_add]
              have : n * (q * c2) ≤ n * (q * d) := Nat.mul_le_mul_left n (Nat.mul_le_mul_left q (by omega))
              omega
            · simp only [Nat.mul_zero, Nat.zero_add]; exact h4
          · by_cases h5 : d ≤ lim - b
            · refine ⟨⟨2, by decide⟩, ?_⟩
              simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
              apply wide_of_quotient (k := q - 1) hn9 hM_pos
              · have hgt : (n - 4) * M ≤ n * (q * d) := by omega
                have hq_pos : 0 < q := by omega
                have h1 : q * ((n * (q - 1) + 4) * M) ≤ c2 * ((n - 4) * M) := by
                  have := Nat.mul_le_mul_right M hp5_lo; grind
                have h2 : c2 * ((n - 4) * M) ≤ q * (n * (c2 * d)) := by
                  have := Nat.mul_le_mul_left c2 hgt; grind
                exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) hq_pos
              · exact Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c2 h5)) hp5_hi
            · refine ⟨⟨3, by decide⟩, ?_⟩
              simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
              apply wide_of_quotient (k := q * q - 1) hn9 hM_pos
              · have hd_lo : q * c2 - b ≤ d := by dsimp only [lim] at h5; omega
                exact Nat.le_trans hp6_lo (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c3 hd_lo))
              · exact Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c3 hd_lim)) hp6_hi
  intro d hne; have hdlt := d.isLt
  by_cases hmid : 4 * M ≤ n * d.val ∧ n * d.val ≤ (n - 4) * M
  · refine ⟨⟨0, by decide⟩, ?_⟩
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
               Nat.one_mul, Nat.mod_eq_of_lt hdlt]; exact hmid
  · by_cases hlo : n * d.val < 4 * M
    · have hdle : d.val ≤ lim := by
        cases Nat.lt_or_ge lim d.val with
        | inr h => exact h
        | inl hgt =>
          exfalso
          have h1 : q * c2 ≤ d.val := by dsimp only [lim] at hgt; omega
          have : n * (q * c2) ≤ n * d.val := Nat.mul_le_mul_left n h1
          omega
      exact hsmall d.val (by omega) hdle
    · let e := M - d.val
      have hne_lt : n * e < 4 * M := by
        have h1 : n * e + n * d.val = n * M := by rw [← Nat.mul_add, show e + d.val = M by dsimp only [e]; omega]
        have h2 : 4 * M + (n - 4) * M = n * M := by rw [← Nat.add_mul, show 4 + (n - 4) = n by omega]
        omega
      have hele : e ≤ lim := by
        cases Nat.lt_or_ge lim e with
        | inr h => exact h
        | inl hgt =>
          exfalso
          have h1 : q * c2 ≤ e := by dsimp only [lim] at hgt; omega
          have : n * (q * c2) ≤ n * e := Nat.mul_le_mul_left n h1
          omega
      obtain ⟨k, hk⟩ := hsmall e (by omega) hele
      refine ⟨k, ?_⟩
      have hsym := wide_neg_symm hn9 hM_pos (by omega : e < M) hk
      have hsub : M - e = d.val := by dsimp only [e]; omega
      rwa [hsub] at hsym

/-- Closed-form base size `M(q) = ⌊(4q + 1) · q · (q² + ⌊q/4⌋) / 4⌋` for all `q ≥ 4`. -/
def shannon1Mod4_M (q : Nat) : Nat :=
  (4 * q + 1) * q * (q * q + q / 4) / 4

/-- Closed-form 4-multiplier vector `[1, q, c₂(q), c₃(q)]` covering all four mod-4 classes of `q ≥ 4`. -/
def shannon1Mod4_c (q : Nat) : Fin 4 → Nat :=
  let t := q / 4
  let r := q % 4
  let c2 := q * q + t
  let c3 := if r = 2 then q * c2 + 2 * t else if r = 3 then q * c2 + 3 * t + 1 else q * c2
  fun k => [1, q, c2, c3][k.val]!

/-- Exact `O(1)` Shifted Baumert lower bound on `C_{4q+3}^{⊠8}` derived from `shannon1Mod4_c q`. -/
def shannon3Mod4_O1_lb (q : Nat) : Nat :=
  let n := 4 * q + 1
  let M := shannon1Mod4_M q
  let c := shannon1Mod4_c q
  let Hsum := exactHitO1 n M (c ⟨0, by decide⟩) + exactHitO1 n M (c ⟨1, by decide⟩) +
              exactHitO1 n M (c ⟨2, by decide⟩) + exactHitO1 n M (c ⟨3, by decide⟩)
  M * (n + 4) ^ 4 + Hsum * (n + 4) ^ 3

/-- Unified cyclic-quotient covering certificate for ALL `q ≥ 4` (all 4 mod-4 residue classes). -/
theorem shannon1Mod4_cover_all_q (q : Nat) (hq : 4 ≤ q) :
    0 < shannon1Mod4_M q ∧
    IsCyclicQuotientCover (4 * q + 1) (shannon1Mod4_M q) (shannon1Mod4_c q) := by
  let t := q / 4
  have ht : 1 ≤ t := by dsimp only [t]; omega
  let u := t - 1
  have htu : t = u + 1 := by omega
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with hr0 | hr1 | hr2 | hr3
  · -- Class r = 0: q = 4u + 4
    let n := 4 * q + 1; let c2 := q * q + t; let c3 := q * c2; let b := 4 * t - 1; let M := shannon1Mod4_M q
    have hq_u : q = 4 * u + 4 := by dsimp only [u, t]; omega
    have hn_u : n = 16 * u + 17 := by dsimp only [n]; omega
    have hnm4 : n - 4 = 16 * u + 13 := by omega
    have hqm1 : q - 1 = 4 * u + 3 := by omega
    have hq2m1 : q * q - 1 = 16 * u * u + 32 * u + 15 := by have : q * q = (16 * u * u + 32 * u + 15) + 1 := by rw [hq_u]; grind
                                                            omega
    have hc2_u : c2 = 16 * u * u + 33 * u + 17 := by dsimp only [c2]; rw [hq_u, htu]; grind
    have hc2mq : c2 - q = 16 * u * u + 29 * u + 13 := by have : c2 = (16 * u * u + 29 * u + 13) + q := by rw [hc2_u, hq_u]; omega
                                                         omega
    have hc2m1 : c2 - 1 = 16 * u * u + 33 * u + 16 := by omega
    have hqc2_u : q * c2 = 64 * u * u * u + 196 * u * u + 200 * u + 68 := by rw [hq_u, hc2_u]; grind
    have hc3_u : c3 = 64 * u * u * u + 196 * u * u + 200 * u + 68 := hqc2_u
    have hqc2m1 : q * c2 - 1 = 64 * u * u * u + 196 * u * u + 200 * u + 67 := by omega
    have hb_u : b = 4 * u + 3 := by dsimp only [b]; omega
    have hqc2mb : q * c2 - b = 64 * u * u * u + 196 * u * u + 196 * u + 65 := by
      have : q * c2 = (64 * u * u * u + 196 * u * u + 196 * u + 65) + b := by rw [hqc2_u, hb_u]; omega
      omega
    have hqc2m1mb : q * c2 - 1 - b = 64 * u * u * u + 196 * u * u + 196 * u + 64 := by omega
    have h4M_eq : 4 * M = n * (q * c2) := by
      dsimp only [M, shannon1Mod4_M, n, c2, t]
      have hdvd : 4 ∣ (4 * q + 1) * q * (q * q + q / 4) := by
        refine ⟨(4 * q + 1) * (u + 1) * (q * q + q / 4), ?_⟩; rw [hq_u]; grind
      have hmul := Nat.mul_div_cancel' hdvd; grind
    have hM_pos : 0 < M := by
      have : 17 * 68 ≤ 4 * M := by rw [h4M_eq, hn_u, hqc2_u]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    have hc_eq : shannon1Mod4_c q = fun k => [1, q, c2, c3][k.val]! := by
      funext k; dsimp only [shannon1Mod4_c, c2, c3, t]; simp [hr0]
    rw [hc_eq]
    refine ⟨hM_pos, six_piece_cover n q c2 c3 b M (by omega) (by omega) (by omega)
      (by rw [hqc2_u, hc2_u]; grind) (by rw [hqc2_u, hc2_u, hb_u]; grind) (by omega) hM_pos (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n - 4) * M) = (n - 4) * (n * (q * c2)) := by rw [← h4M_eq]; grind
      rw [h1, hnm4, hqc2_u, hqm1, hc3_u, hn_u]
      have hid : (16 * u + 13) * ((16 * u + 17) * (64 * u * u * u + 196 * u * u + 200 * u + 68)) =
          4 * ((16 * u + 17) * ((64 * u * u * u + 196 * u * u + 200 * u + 68) * (4 * u + 3))) +
          (1156 + 4488 * u + 6532 * u * u + 4224 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n - 4) * M) = (n - 4) * (n * (q * c2)) := by rw [← h4M_eq]; grind
      rw [h1, hnm4, hqc2_u, hc2mq, hc2_u, hn_u]
      have hid : (16 * u + 13) * ((16 * u + 17) * (64 * u * u * u + 196 * u * u + 200 * u + 68)) =
          4 * ((16 * u + 17) * ((16 * u * u + 33 * u + 17) * (16 * u * u + 29 * u + 13))) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q - 1) + 4) * M) = (n * (q - 1) + 4) * (n * (q * c2)) := by rw [← h4M_eq]; grind
      rw [h1, hqm1, hqc2_u, hc2mq, hc3_u, hn_u]
      have hid : 4 * ((16 * u + 17) * ((64 * u * u * u + 196 * u * u + 200 * u + 68) * (16 * u * u + 29 * u + 13 + 1))) =
          ((16 * u + 17) * (4 * u + 3) + 4) * ((16 * u + 17) * (64 * u * u * u + 196 * u * u + 200 * u + 68)) +
          (1156 + 4488 * u + 6532 * u * u + 4224 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q - 1) + (n - 4)) * M) = (n * (q - 1) + (n - 4)) * (n * (q * c2)) := by rw [← h4M_eq]; grind
      rw [h1, hqm1, hnm4, hqc2_u, hc2m1, hc3_u, hn_u]
      have hid : ((16 * u + 17) * (4 * u + 3) + (16 * u + 13)) *
            ((16 * u + 17) * (64 * u * u * u + 196 * u * u + 200 * u + 68)) =
          4 * ((16 * u + 17) * ((64 * u * u * u + 196 * u * u + 200 * u + 68) * (16 * u * u + 33 * u + 16))) := by grind
      omega
    · rw [hqm1, hnm4, hq_u, hc2_u, hn_u]
      have hid : (16 * u * u + 33 * u + 17) * (16 * u + 13) =
          (4 * u + 4) * ((16 * u + 17) * (4 * u + 3) + 4) + (1 + 17 * u + 16 * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q - 1) + (n - 4)) * M) = (n * (q - 1) + (n - 4)) * (n * (q * c2)) := by rw [← h4M_eq]; grind
      rw [h1, hqm1, hnm4, hqc2m1mb, hqc2_u, hc2_u, hn_u]
      have hid : ((16 * u + 17) * (4 * u + 3) + (16 * u + 13)) *
            ((16 * u + 17) * (64 * u * u * u + 196 * u * u + 200 * u + 68)) =
          4 * ((16 * u + 17) * ((16 * u * u + 33 * u + 17) * (64 * u * u * u + 196 * u * u + 196 * u + 64))) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q * q - 1) + 4) * M) = (n * (q * q - 1) + 4) * (n * (q * c2)) := by rw [← h4M_eq]; grind
      rw [h1, hq2m1, hqc2mb, hqc2_u, hc3_u, hn_u]
      have hid : 4 * ((16 * u + 17) * ((64 * u * u * u + 196 * u * u + 200 * u + 68) * (64 * u * u * u + 196 * u * u + 196 * u + 65))) =
          ((16 * u + 17) * (16 * u * u + 32 * u + 15) + 4) * ((16 * u + 17) * (64 * u * u * u + 196 * u * u + 200 * u + 68)) +
          (1156 + 4488 * u + 6532 * u * u + 4224 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q * q - 1) + (n - 4)) * M) = (n * (q * q - 1) + (n - 4)) * (n * (q * c2)) := by rw [← h4M_eq]; grind
      rw [h1, hq2m1, hnm4, hqc2m1, hqc2_u, hc3_u, hn_u]
      have hid : ((16 * u + 17) * (16 * u * u + 32 * u + 15) + (16 * u + 13)) *
            ((16 * u + 17) * (64 * u * u * u + 196 * u * u + 200 * u + 68)) =
          4 * ((16 * u + 17) * ((64 * u * u * u + 196 * u * u + 200 * u + 68) * (64 * u * u * u + 196 * u * u + 200 * u + 67))) := by grind
      omega
  · -- Class r = 1: q = 4u + 5
    let n := 4 * q + 1; let c2 := q * q + t; let c3 := q * c2; let b := 3 * t; let M := shannon1Mod4_M q
    have hq_u : q = 4 * u + 5 := by dsimp only [u, t]; omega
    have hn_u : n = 16 * u + 21 := by dsimp only [n]; omega
    have hnm4 : n - 4 = 16 * u + 17 := by omega
    have hqm1 : q - 1 = 4 * u + 4 := by omega
    have hq2m1 : q * q - 1 = 16 * u * u + 40 * u + 24 := by have : q * q = (16 * u * u + 40 * u + 24) + 1 := by rw [hq_u]; grind
                                                            omega
    have hc2_u : c2 = 16 * u * u + 41 * u + 26 := by dsimp only [c2]; rw [hq_u, htu]; grind
    have hc2mq : c2 - q = 16 * u * u + 37 * u + 21 := by have : c2 = (16 * u * u + 37 * u + 21) + q := by rw [hc2_u, hq_u]; omega
                                                         omega
    have hc2m1 : c2 - 1 = 16 * u * u + 41 * u + 25 := by omega
    have hqc2_u : q * c2 = 64 * u * u * u + 244 * u * u + 309 * u + 130 := by rw [hq_u, hc2_u]; grind
    have hc3_u : c3 = 64 * u * u * u + 244 * u * u + 309 * u + 130 := hqc2_u
    have hqc2m1 : q * c2 - 1 = 64 * u * u * u + 244 * u * u + 309 * u + 129 := by omega
    have hb_u : b = 3 * u + 3 := by dsimp only [b]; omega
    have hqc2mb : q * c2 - b = 64 * u * u * u + 244 * u * u + 306 * u + 127 := by
      have : q * c2 = (64 * u * u * u + 244 * u * u + 306 * u + 127) + b := by rw [hqc2_u, hb_u]; omega
      omega
    have hqc2m1mb : q * c2 - 1 - b = 64 * u * u * u + 244 * u * u + 306 * u + 126 := by omega
    have hM_def : M = n * (q * c2) / 4 := by dsimp only [M, shannon1Mod4_M, n, c2, t]; congr 1; grind
    have h4M_hi : 4 * M ≤ n * (q * c2) := by rw [hM_def]; exact Nat.mul_div_le _ 4
    have h4M_lo : n * (q * c2) - 3 ≤ 4 * M := by
      rw [hM_def]; have := Nat.div_add_mod (n * (q * c2)) 4; have := Nat.mod_lt (n * (q * c2)) (by decide : 0 < 4); omega
    have hge3 : 3 ≤ n * (q * c2) := by rw [hn_u, hqc2_u]; grind
    have hM_pos : 0 < M := by
      have : 21 * 130 ≤ n * (q * c2) := by rw [hn_u, hqc2_u]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    have hc_eq : shannon1Mod4_c q = fun k => [1, q, c2, c3][k.val]! := by
      funext k; dsimp only [shannon1Mod4_c, c2, c3, t]; simp [hr1]
    rw [hc_eq]
    refine ⟨hM_pos, six_piece_cover n q c2 c3 b M (by omega) (by omega) (by omega)
      (by rw [hqc2_u, hc2_u]; grind) (by rw [hqc2_u, hc2_u, hb_u]; grind) (by omega) hM_pos h4M_hi ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n - 4) * (n * (q * c2) - 3) ≤ 4 * ((n - 4) * M) := by have := Nat.mul_le_mul_left (n - 4) h4M_lo; grind
      refine Nat.le_trans ?_ hstep; apply mul_sub_le_of_add hge3; rw [hnm4, hqc2_u, hqm1, hc3_u, hn_u]
      have hid : (16 * u + 17) * ((16 * u + 21) * (64 * u * u * u + 244 * u * u + 309 * u + 130)) =
          4 * ((16 * u + 21) * ((64 * u * u * u + 244 * u * u + 309 * u + 130) * (4 * u + 4))) +
          (16 * u + 17) * 3 + (2679 + 8521 * u + 10068 * u * u + 5248 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n - 4) * (n * (q * c2) - 3) ≤ 4 * ((n - 4) * M) := by have := Nat.mul_le_mul_left (n - 4) h4M_lo; grind
      refine Nat.le_trans ?_ hstep; apply mul_sub_le_of_add hge3; rw [hnm4, hqc2_u, hc2mq, hc2_u, hn_u]
      have hid : (16 * u + 17) * ((16 * u + 21) * (64 * u * u * u + 244 * u * u + 309 * u + 130)) =
          4 * ((16 * u + 21) * ((16 * u * u + 41 * u + 26) * (16 * u * u + 37 * u + 21))) +
          (16 * u + 17) * 3 + (495 + 1229 * u + 992 * u * u + 256 * u * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q - 1) + 4) * M) ≤ (n * (q - 1) + 4) * (n * (q * c2)) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + 4) h4M_hi; grind
      refine Nat.le_trans h1 ?_; rw [hqm1, hqc2_u, hc2mq, hc3_u, hn_u]
      have hid : 4 * ((16 * u + 21) * ((64 * u * u * u + 244 * u * u + 309 * u + 130) * (16 * u * u + 37 * u + 21 + 1))) =
          ((16 * u + 21) * (4 * u + 4) + 4) * ((16 * u + 21) * (64 * u * u * u + 244 * u * u + 309 * u + 130)) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep; apply mul_sub_le_of_add hge3; rw [hqm1, hnm4, hqc2_u, hc2m1, hc3_u, hn_u]
      have hid : ((16 * u + 21) * (4 * u + 4) + (16 * u + 17)) *
            ((16 * u + 21) * (64 * u * u * u + 244 * u * u + 309 * u + 130)) =
          4 * ((16 * u + 21) * ((64 * u * u * u + 244 * u * u + 309 * u + 130) * (16 * u * u + 41 * u + 25))) +
          ((16 * u + 21) * (4 * u + 4) + (16 * u + 17)) * 3 +
          (2427 + 8077 * u + 9876 * u * u + 5248 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · rw [hqm1, hnm4, hq_u, hc2_u, hn_u]
      have hid : (16 * u * u + 41 * u + 26) * (16 * u + 17) =
          (4 * u + 5) * ((16 * u + 21) * (4 * u + 4) + 4) + (2 + 21 * u + 16 * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep; apply mul_sub_le_of_add hge3; rw [hqm1, hnm4, hqc2m1mb, hqc2_u, hc2_u, hn_u]
      have hid : ((16 * u + 21) * (4 * u + 4) + (16 * u + 17)) *
            ((16 * u + 21) * (64 * u * u * u + 244 * u * u + 309 * u + 130)) =
          4 * ((16 * u + 21) * ((16 * u * u + 41 * u + 26) * (64 * u * u * u + 244 * u * u + 306 * u + 126))) +
          ((16 * u + 21) * (4 * u + 4) + (16 * u + 17)) * 3 +
          (243 + 785 * u + 800 * u * u + 256 * u * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q * q - 1) + 4) * M) ≤ (n * (q * q - 1) + 4) * (n * (q * c2)) := by
        have := Nat.mul_le_mul_left (n * (q * q - 1) + 4) h4M_hi; grind
      refine Nat.le_trans h1 ?_; rw [hq2m1, hqc2mb, hqc2_u, hc3_u, hn_u]
      have hid : 4 * ((16 * u + 21) * ((64 * u * u * u + 244 * u * u + 309 * u + 130) * (64 * u * u * u + 244 * u * u + 306 * u + 127))) =
          ((16 * u + 21) * (16 * u * u + 40 * u + 24) + 4) * ((16 * u + 21) * (64 * u * u * u + 244 * u * u + 309 * u + 130)) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q * q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q * q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q * q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep; apply mul_sub_le_of_add hge3; rw [hq2m1, hnm4, hqc2m1, hqc2_u, hc3_u, hn_u]
      have hid : ((16 * u + 21) * (16 * u * u + 40 * u + 24) + (16 * u + 17)) *
            ((16 * u + 21) * (64 * u * u * u + 244 * u * u + 309 * u + 130)) =
          4 * ((16 * u + 21) * ((64 * u * u * u + 244 * u * u + 309 * u + 130) * (64 * u * u * u + 244 * u * u + 309 * u + 129))) +
          ((16 * u + 21) * (16 * u * u + 40 * u + 24) + (16 * u + 17)) * 3 +
          (12087 + 50045 * u + 81688 * u * u + 65744 * u * u * u +
           26112 * u * u * u * u + 4096 * u * u * u * u * u) := by grind
      omega
  · -- Class r = 2: q = 4u + 6
    let n := 4 * q + 1; let c2 := q * q + t; let c3 := q * c2 + 2 * t; let b := 3 * t; let M := shannon1Mod4_M q
    have hq_u : q = 4 * u + 6 := by dsimp only [u, t]; omega
    have hn_u : n = 16 * u + 25 := by dsimp only [n]; omega
    have hnm4 : n - 4 = 16 * u + 21 := by omega
    have hqm1 : q - 1 = 4 * u + 5 := by omega
    have hq2m1 : q * q - 1 = 16 * u * u + 48 * u + 35 := by have : q * q = (16 * u * u + 48 * u + 35) + 1 := by rw [hq_u]; grind
                                                            omega
    have hc2_u : c2 = 16 * u * u + 49 * u + 37 := by dsimp only [c2]; rw [hq_u, htu]; grind
    have hc2mq : c2 - q = 16 * u * u + 45 * u + 31 := by have : c2 = (16 * u * u + 45 * u + 31) + q := by rw [hc2_u, hq_u]; omega
                                                         omega
    have hc2m1 : c2 - 1 = 16 * u * u + 49 * u + 36 := by omega
    have hqc2_u : q * c2 = 64 * u * u * u + 292 * u * u + 442 * u + 222 := by rw [hq_u, hc2_u]; grind
    have hc3_u : c3 = 64 * u * u * u + 292 * u * u + 444 * u + 224 := by dsimp only [c3]; rw [hqc2_u, htu]; grind
    have hqc2m1 : q * c2 - 1 = 64 * u * u * u + 292 * u * u + 442 * u + 221 := by omega
    have hb_u : b = 3 * u + 3 := by dsimp only [b]; omega
    have hqc2mb : q * c2 - b = 64 * u * u * u + 292 * u * u + 439 * u + 219 := by
      have : q * c2 = (64 * u * u * u + 292 * u * u + 439 * u + 219) + b := by rw [hqc2_u, hb_u]; omega
      omega
    have hqc2m1mb : q * c2 - 1 - b = 64 * u * u * u + 292 * u * u + 439 * u + 218 := by omega
    have hM_def : M = n * (q * c2) / 4 := by dsimp only [M, shannon1Mod4_M, n, c2, t]; congr 1; grind
    have h4M_hi : 4 * M ≤ n * (q * c2) := by rw [hM_def]; exact Nat.mul_div_le _ 4
    have h4M_lo : n * (q * c2) - 3 ≤ 4 * M := by
      rw [hM_def]; have := Nat.div_add_mod (n * (q * c2)) 4; have := Nat.mod_lt (n * (q * c2)) (by decide : 0 < 4); omega
    have hge3 : 3 ≤ n * (q * c2) := by rw [hn_u, hqc2_u]; grind
    have hM_pos : 0 < M := by
      have : 25 * 222 ≤ n * (q * c2) := by rw [hn_u, hqc2_u]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    have hc_eq : shannon1Mod4_c q = fun k => [1, q, c2, c3][k.val]! := by
      funext k; dsimp only [shannon1Mod4_c, c2, c3, t]; simp [hr2]
    rw [hc_eq]
    refine ⟨hM_pos, six_piece_cover n q c2 c3 b M (by omega) (by omega) (by omega)
      (by rw [hqc2_u, hc2_u]; grind) (by rw [hqc2_u, hc2_u, hb_u]; grind) (by dsimp only [c3]; omega) hM_pos h4M_hi ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n - 4) * (n * (q * c2) - 3) ≤ 4 * ((n - 4) * M) := by have := Nat.mul_le_mul_left (n - 4) h4M_lo; grind
      refine Nat.le_trans ?_ hstep; apply mul_sub_le_of_add hge3; rw [hnm4, hqc2_u, hqm1, hc3_u, hn_u]
      have hid : (16 * u + 21) * ((16 * u + 25) * (64 * u * u * u + 292 * u * u + 442 * u + 222)) =
          4 * ((16 * u + 25) * ((64 * u * u * u + 292 * u * u + 444 * u + 224) * (4 * u + 5))) +
          (16 * u + 21) * 3 + (4487 + 12114 * u + 12420 * u * u + 5760 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n - 4) * (n * (q * c2) - 3) ≤ 4 * ((n - 4) * M) := by have := Nat.mul_le_mul_left (n - 4) h4M_lo; grind
      refine Nat.le_trans ?_ hstep; apply mul_sub_le_of_add hge3; rw [hnm4, hqc2_u, hc2mq, hc2_u, hn_u]
      have hid : (16 * u + 21) * ((16 * u + 25) * (64 * u * u * u + 292 * u * u + 442 * u + 222)) =
          4 * ((16 * u + 25) * ((16 * u * u + 49 * u + 37) * (16 * u * u + 45 * u + 31))) +
          (16 * u + 21) * 3 + (1787 + 3586 * u + 2368 * u * u + 512 * u * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q - 1) + 4) * M) ≤ (n * (q - 1) + 4) * (n * (q * c2)) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + 4) h4M_hi; grind
      refine Nat.le_trans h1 ?_; rw [hqm1, hqc2_u, hc2mq, hc3_u, hn_u]
      have hid : 4 * ((16 * u + 25) * ((64 * u * u * u + 292 * u * u + 444 * u + 224) * (16 * u * u + 45 * u + 31 + 1))) =
          ((16 * u + 25) * (4 * u + 5) + 4) * ((16 * u + 25) * (64 * u * u * u + 292 * u * u + 442 * u + 222)) +
          (850 + 4894 * u + 7684 * u * u + 4736 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep; apply mul_sub_le_of_add hge3; rw [hqm1, hnm4, hqc2_u, hc2m1, hc3_u, hn_u]
      have hid : ((16 * u + 25) * (4 * u + 5) + (16 * u + 21)) *
            ((16 * u + 25) * (64 * u * u * u + 292 * u * u + 442 * u + 222)) =
          4 * ((16 * u + 25) * ((64 * u * u * u + 292 * u * u + 444 * u + 224) * (16 * u * u + 49 * u + 36))) +
          ((16 * u + 25) * (4 * u + 5) + (16 * u + 21)) * 3 +
          (3462 + 7008 * u + 4672 * u * u + 1024 * u * u * u) := by grind
      omega
    · rw [hqm1, hnm4, hq_u, hc2_u, hn_u]
      have hid : (16 * u * u + 49 * u + 37) * (16 * u + 21) =
          (4 * u + 6) * ((16 * u + 25) * (4 * u + 5) + 4) + (3 + 25 * u + 16 * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep; apply mul_sub_le_of_add hge3; rw [hqm1, hnm4, hqc2m1mb, hqc2_u, hc2_u, hn_u]
      have hid : ((16 * u + 25) * (4 * u + 5) + (16 * u + 21)) *
            ((16 * u + 25) * (64 * u * u * u + 292 * u * u + 442 * u + 222)) =
          4 * ((16 * u + 25) * ((16 * u * u + 49 * u + 37) * (64 * u * u * u + 292 * u * u + 439 * u + 218))) +
          ((16 * u + 25) * (4 * u + 5) + (16 * u + 21)) * 3 +
          (3262 + 10380 * u + 11812 * u * u + 5760 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q * q - 1) + 4) * M) ≤ (n * (q * q - 1) + 4) * (n * (q * c2)) := by
        have := Nat.mul_le_mul_left (n * (q * q - 1) + 4) h4M_hi; grind
      refine Nat.le_trans h1 ?_; rw [hq2m1, hqc2mb, hqc2_u, hc3_u, hn_u]
      have hid : 4 * ((16 * u + 25) * ((64 * u * u * u + 292 * u * u + 444 * u + 224) * (64 * u * u * u + 292 * u * u + 439 * u + 219))) =
          ((16 * u + 25) * (16 * u * u + 48 * u + 35) + 4) * ((16 * u + 25) * (64 * u * u * u + 292 * u * u + 442 * u + 222)) +
          (27150 + 93626 * u + 128900 * u * u + 88464 * u * u * u + 30208 * u * u * u * u + 4096 * u * u * u * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q * q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q * q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q * q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep; apply mul_sub_le_of_add hge3; rw [hq2m1, hnm4, hqc2m1, hqc2_u, hc3_u, hn_u]
      have hid : ((16 * u + 25) * (16 * u * u + 48 * u + 35) + (16 * u + 21)) *
            ((16 * u + 25) * (64 * u * u * u + 292 * u * u + 442 * u + 222)) =
          4 * ((16 * u + 25) * ((64 * u * u * u + 292 * u * u + 444 * u + 224) * (64 * u * u * u + 292 * u * u + 442 * u + 221))) +
          ((16 * u + 25) * (16 * u * u + 48 * u + 35) + (16 * u + 21)) * 3 +
          (19712 + 53408 * u + 54112 * u * u + 24320 * u * u * u + 4096 * u * u * u * u) := by grind
      omega
  · -- Class r = 3: q = 4u + 7
    let n := 4 * q + 1; let c2 := q * q + t; let c3 := q * c2 + 3 * t + 1; let b := t; let M := shannon1Mod4_M q
    have hq_u : q = 4 * u + 7 := by dsimp only [u, t]; omega
    have hn_u : n = 16 * u + 29 := by dsimp only [n]; omega
    have hnm4 : n - 4 = 16 * u + 25 := by omega
    have hqm1 : q - 1 = 4 * u + 6 := by omega
    have hq2m1 : q * q - 1 = 16 * u * u + 56 * u + 48 := by have : q * q = (16 * u * u + 56 * u + 48) + 1 := by rw [hq_u]; grind
                                                            omega
    have hc2_u : c2 = 16 * u * u + 57 * u + 50 := by dsimp only [c2]; rw [hq_u, htu]; grind
    have hc2mq : c2 - q = 16 * u * u + 53 * u + 43 := by have : c2 = (16 * u * u + 53 * u + 43) + q := by rw [hc2_u, hq_u]; omega
                                                         omega
    have hc2m1 : c2 - 1 = 16 * u * u + 57 * u + 49 := by omega
    have hqc2_u : q * c2 = 64 * u * u * u + 340 * u * u + 599 * u + 350 := by rw [hq_u, hc2_u]; grind
    have hc3_u : c3 = 64 * u * u * u + 340 * u * u + 602 * u + 354 := by dsimp only [c3]; rw [hqc2_u, htu]; grind
    have hqc2m1 : q * c2 - 1 = 64 * u * u * u + 340 * u * u + 599 * u + 349 := by omega
    have hb_u : b = u + 1 := by dsimp only [b]; omega
    have hqc2mb : q * c2 - b = 64 * u * u * u + 340 * u * u + 598 * u + 349 := by
      have : q * c2 = (64 * u * u * u + 340 * u * u + 598 * u + 349) + b := by rw [hqc2_u, hb_u]; omega
      omega
    have hqc2m1mb : q * c2 - 1 - b = 64 * u * u * u + 340 * u * u + 598 * u + 348 := by omega
    have hM_def : M = n * (q * c2) / 4 := by dsimp only [M, shannon1Mod4_M, n, c2, t]; congr 1; grind
    have h4M_hi : 4 * M ≤ n * (q * c2) := by rw [hM_def]; exact Nat.mul_div_le _ 4
    have h4M_lo : n * (q * c2) - 3 ≤ 4 * M := by
      rw [hM_def]; have := Nat.div_add_mod (n * (q * c2)) 4; have := Nat.mod_lt (n * (q * c2)) (by decide : 0 < 4); omega
    have hge3 : 3 ≤ n * (q * c2) := by rw [hn_u, hqc2_u]; grind
    have hM_pos : 0 < M := by
      have : 29 * 350 ≤ n * (q * c2) := by rw [hn_u, hqc2_u]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    have hc_eq : shannon1Mod4_c q = fun k => [1, q, c2, c3][k.val]! := by
      funext k; dsimp only [shannon1Mod4_c, c2, c3, t]; simp [hr3]
    rw [hc_eq]
    refine ⟨hM_pos, six_piece_cover n q c2 c3 b M (by omega) (by omega) (by omega)
      (by rw [hqc2_u, hc2_u]; grind) (by rw [hqc2_u, hc2_u, hb_u]; grind) (by dsimp only [c3]; omega) hM_pos h4M_hi ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n - 4) * (n * (q * c2) - 3) ≤ 4 * ((n - 4) * M) := by have := Nat.mul_le_mul_left (n - 4) h4M_lo; grind
      refine Nat.le_trans ?_ hstep; apply mul_sub_le_of_add hge3; rw [hnm4, hqc2_u, hqm1, hc3_u, hn_u]
      have hid : (16 * u + 25) * ((16 * u + 29) * (64 * u * u * u + 340 * u * u + 599 * u + 350)) =
          4 * ((16 * u + 29) * ((64 * u * u * u + 340 * u * u + 602 * u + 354) * (4 * u + 6))) +
          (16 * u + 25) * 3 + (7291 + 17443 * u + 15876 * u * u + 6528 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n - 4) * (n * (q * c2) - 3) ≤ 4 * ((n - 4) * M) := by have := Nat.mul_le_mul_left (n - 4) h4M_lo; grind
      refine Nat.le_trans ?_ hstep; apply mul_sub_le_of_add hge3; rw [hnm4, hqc2_u, hc2mq, hc2_u, hn_u]
      have hid : (16 * u + 25) * ((16 * u + 29) * (64 * u * u * u + 340 * u * u + 599 * u + 350)) =
          4 * ((16 * u + 29) * ((16 * u * u + 57 * u + 50) * (16 * u * u + 53 * u + 43))) +
          (16 * u + 25) * 3 + (4275 + 7311 * u + 4128 * u * u + 768 * u * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q - 1) + 4) * M) ≤ (n * (q - 1) + 4) * (n * (q * c2)) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + 4) h4M_hi; grind
      refine Nat.le_trans h1 ?_; rw [hqm1, hqc2_u, hc2mq, hc3_u, hn_u]
      have hid : 4 * ((16 * u + 29) * ((64 * u * u * u + 340 * u * u + 602 * u + 354) * (16 * u * u + 53 * u + 43 + 1))) =
          ((16 * u + 29) * (4 * u + 6) + 4) * ((16 * u + 29) * (64 * u * u * u + 340 * u * u + 599 * u + 350)) +
          (116 + 5226 * u + 8996 * u * u + 5248 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep; apply mul_sub_le_of_add hge3; rw [hqm1, hnm4, hqc2_u, hc2m1, hc3_u, hn_u]
      have hid : ((16 * u + 29) * (4 * u + 6) + (16 * u + 25)) *
            ((16 * u + 29) * (64 * u * u * u + 340 * u * u + 599 * u + 350)) =
          4 * ((16 * u + 29) * ((64 * u * u * u + 340 * u * u + 602 * u + 354) * (16 * u * u + 57 * u + 49))) +
          ((16 * u + 29) * (4 * u + 6) + (16 * u + 25)) * 3 +
          (7117 + 12185 * u + 6880 * u * u + 1280 * u * u * u) := by grind
      omega
    · rw [hqm1, hnm4, hq_u, hc2_u, hn_u]
      have hid : (16 * u * u + 57 * u + 50) * (16 * u + 25) =
          (4 * u + 7) * ((16 * u + 29) * (4 * u + 6) + 4) + (4 + 29 * u + 16 * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep; apply mul_sub_le_of_add hge3; rw [hqm1, hnm4, hqc2m1mb, hqc2_u, hc2_u, hn_u]
      have hid : ((16 * u + 29) * (4 * u + 6) + (16 * u + 25)) *
            ((16 * u + 29) * (64 * u * u * u + 340 * u * u + 599 * u + 350)) =
          4 * ((16 * u + 29) * ((16 * u * u + 57 * u + 50) * (64 * u * u * u + 340 * u * u + 598 * u + 348))) +
          ((16 * u + 29) * (4 * u + 6) + (16 * u + 25)) * 3 +
          (853 + 1769 * u + 1184 * u * u + 256 * u * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q * q - 1) + 4) * M) ≤ (n * (q * q - 1) + 4) * (n * (q * c2)) := by
        have := Nat.mul_le_mul_left (n * (q * q - 1) + 4) h4M_hi; grind
      refine Nat.le_trans h1 ?_; rw [hq2m1, hqc2mb, hqc2_u, hc3_u, hn_u]
      have hid : 4 * ((16 * u + 29) * ((64 * u * u * u + 340 * u * u + 602 * u + 354) * (64 * u * u * u + 340 * u * u + 598 * u + 349))) =
          ((16 * u + 29) * (16 * u * u + 56 * u + 48) + 4) * ((16 * u + 29) * (64 * u * u * u + 340 * u * u + 599 * u + 350)) +
          (161936 + 488268 * u + 585960 * u * u + 349872 * u * u * u + 103936 * u * u * u * u + 12288 * u * u * u * u * u) := by grind
      omega
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q * q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q * q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q * q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep; apply mul_sub_le_of_add hge3; rw [hq2m1, hnm4, hqc2m1, hqc2_u, hc3_u, hn_u]
      have hid : ((16 * u + 29) * (16 * u * u + 56 * u + 48) + (16 * u + 25)) *
            ((16 * u + 29) * (64 * u * u * u + 340 * u * u + 599 * u + 350)) =
          4 * ((16 * u + 29) * ((64 * u * u * u + 340 * u * u + 602 * u + 354) * (64 * u * u * u + 340 * u * u + 599 * u + 349))) +
          ((16 * u + 29) * (16 * u * u + 56 * u + 48) + (16 * u + 25)) * 3 +
          (46963 + 108235 * u + 93332 * u * u + 35712 * u * u * u + 5120 * u * u * u * u) := by grind
      omega

/-- Instant `O(1)` constructive `C_{4q+3}^{⊠8}` independent set theorem for EVERY `q ≥ 4`. -/
theorem shannon3Mod4_O1_indep (q : Nat) (hq : 4 ≤ q) :
    HasCycleStrongPowIndep (4 * q + 3) 8 (shannon3Mod4_O1_lb q) := by
  obtain ⟨hM_pos, hcov⟩ := shannon1Mod4_cover_all_q q hq
  have hlift := shifted_baumert_cyclic_quotient_d8_lb (h := 2 * q) (by omega) hM_pos (shannon1Mod4_c q)
    (by simpa [show 2 * (2 * q) + 1 = 4 * q + 1 by omega] using hcov)
  simpa [shannon3Mod4_O1_lb, show 2 * (2 * q) + 1 = 4 * q + 1 by omega,
         show 4 * q + 1 + 2 = 4 * q + 3 by omega] using hlift

/-- **CROWN THEOREM 2D — UNIVERSAL ALL-`n ≡ 3 (mod 4)` (`n ≥ 19`) `D = 8` SHANNON CLOSURE:**
    For **EVERY** `q ≥ 4` (i.e. EVERY odd cycle `n = 4q + 3 ≥ 19` to `∞`!),
    `α(C_{4q+3}^{⊠8}) ≥ shannon3Mod4_O1_lb q ≥ shannon1Mod4_M q · (4q + 5)^4 > (m² + ⌊m/2⌋)^4`
    (where `m = 2q + 1`), unconditionally beating Hales across ALL `n ≡ 3 (mod 4) ≥ 19`! -/
theorem all_3mod4_d8_shannon_beats_hales (q : Nat) (hq : 4 ≤ q) :
    let m := 2 * q + 1
    HasCycleStrongPowIndep (4 * q + 3) 8 (shannon3Mod4_O1_lb q) ∧
    (m * m + m / 2) ^ 4 < shannon3Mod4_O1_lb q := by
  refine ⟨shannon3Mod4_O1_indep q hq, ?_⟩
  have hbase_le : shannon1Mod4_M q * (4 * q + 5) ^ 4 ≤ shannon3Mod4_O1_lb q := by
    unfold shannon3Mod4_O1_lb; simp only [show 4 * q + 1 + 4 = 4 * q + 5 by omega]; omega
  refine Nat.lt_of_lt_of_le ?_ hbase_le
  have hm_val : (2 * q + 1) * (2 * q + 1) + (2 * q + 1) / 2 = 4 * q * q + 5 * q + 1 := by
    have : (2 * q + 1) / 2 = q := by omega
    rw [this]; grind
  rw [hm_val]
  let t := q / 4; let u := t - 1
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with hr0 | hr1 | hr2 | hr3
  · have hq_u : q = 4 * u + 4 := by dsimp only [u, t]; omega
    have h4M : 4 * shannon1Mod4_M q = (4 * q + 1) * q * (q * q + (u + 1)) := by
      dsimp only [shannon1Mod4_M]
      have hqdiv : q / 4 = u + 1 := by rw [hq_u]; omega
      rw [hqdiv]
      have hdvd : 4 ∣ (4 * q + 1) * q * (q * q + (u + 1)) := by
        refine ⟨(4 * q + 1) * (u + 1) * (q * q + (u + 1)), ?_⟩; rw [hq_u]; grind
      exact Nat.mul_div_cancel' hdvd
    apply Nat.lt_of_mul_lt_mul_left (a := 4)
    have h4 : 4 * (shannon1Mod4_M q * (4 * q + 5) ^ 4) =
        (4 * q + 1) * q * (q * q + (u + 1)) * (4 * q + 5) ^ 4 := by rw [← h4M]; grind
    rw [h4, hq_u]
    have hid : (4 * (4 * u + 4) + 1) * (4 * u + 4) * ((4 * u + 4) * (4 * u + 4) + (u + 1)) *
          (4 * (4 * u + 4) + 5) ^ 4 =
        4 * (4 * (4 * u + 4) * (4 * u + 4) + 5 * (4 * u + 4) + 1) ^ 4 +
        (16017536 + 103748552 * u + 286434500 * u ^ 2 + 437105024 * u ^ 3 +
         398309376 * u ^ 4 + 216793088 * u ^ 5 + 65273856 * u ^ 6 + 8388608 * u ^ 7) := by grind
    omega
  · have hq_u : q = 4 * u + 5 := by dsimp only [u, t]; omega
    have hqdiv : q / 4 = u + 1 := by rw [hq_u]; omega
    have h4M_lo : (4 * q + 1) * q * (q * q + (u + 1)) - 3 ≤ 4 * shannon1Mod4_M q := by
      dsimp only [shannon1Mod4_M]; rw [hqdiv]
      have := Nat.div_add_mod ((4 * q + 1) * q * (q * q + (u + 1))) 4
      have := Nat.mod_lt ((4 * q + 1) * q * (q * q + (u + 1))) (by decide : 0 < 4); omega
    have hge3 : 3 ≤ (4 * q + 1) * q * (q * q + (u + 1)) :=
      Nat.le_trans (by decide : 3 ≤ 3 * 1 * 1) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    have hgap : 4 * (4 * q * q + 5 * q + 1) ^ 4 < ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 5) ^ 4 := by
      have hsub : ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 5) ^ 4 + 3 * (4 * q + 5) ^ 4 =
          (4 * q + 1) * q * (q * q + (u + 1)) * (4 * q + 5) ^ 4 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hge3]
      have hid : (4 * q + 1) * q * (q * q + (u + 1)) * (4 * q + 5) ^ 4 =
          4 * (4 * q * q + 5 * q + 1) ^ 4 + 3 * (4 * q + 5) ^ 4 +
          (57044871 + 313182745 * u + 726169876 * u ^ 2 + 925114240 * u ^ 3 +
           701011968 * u ^ 4 + 316473344 * u ^ 5 + 78905344 * u ^ 6 + 8388608 * u ^ 7) := by
        rw [hq_u]; grind
      omega
    have hmul : ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 5) ^ 4 ≤
        4 * (shannon1Mod4_M q * (4 * q + 5) ^ 4) := by
      have := Nat.mul_le_mul_right ((4 * q + 5) ^ 4) h4M_lo; grind
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hgap hmul)
  · have hq_u : q = 4 * u + 6 := by dsimp only [u, t]; omega
    have hqdiv : q / 4 = u + 1 := by rw [hq_u]; omega
    have h4M_lo : (4 * q + 1) * q * (q * q + (u + 1)) - 3 ≤ 4 * shannon1Mod4_M q := by
      dsimp only [shannon1Mod4_M]; rw [hqdiv]
      have := Nat.div_add_mod ((4 * q + 1) * q * (q * q + (u + 1))) 4
      have := Nat.mod_lt ((4 * q + 1) * q * (q * q + (u + 1))) (by decide : 0 < 4); omega
    have hge3 : 3 ≤ (4 * q + 1) * q * (q * q + (u + 1)) :=
      Nat.le_trans (by decide : 3 ≤ 3 * 1 * 1) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    have hgap : 4 * (4 * q * q + 5 * q + 1) ^ 4 < ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 5) ^ 4 := by
      have hsub : ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 5) ^ 4 + 3 * (4 * q + 5) ^ 4 =
          (4 * q + 1) * q * (q * q + (u + 1)) * (4 * q + 5) ^ 4 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hge3]
      have hid : (4 * q + 1) * q * (q * q + (u + 1)) * (4 * q + 5) ^ 4 =
          4 * (4 * q * q + 5 * q + 1) ^ 4 + 3 * (4 * q + 5) ^ 4 +
          (171725207 + 807007274 * u + 1600887396 * u ^ 2 + 1743637888 * u ^ 3 +
           1128757248 * u ^ 4 + 435027968 * u ^ 5 + 92536832 * u ^ 6 + 8388608 * u ^ 7) := by
        rw [hq_u]; grind
      omega
    have hmul : ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 5) ^ 4 ≤
        4 * (shannon1Mod4_M q * (4 * q + 5) ^ 4) := by
      have := Nat.mul_le_mul_right ((4 * q + 5) ^ 4) h4M_lo; grind
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hgap hmul)
  · have hq_u : q = 4 * u + 7 := by dsimp only [u, t]; omega
    have hqdiv : q / 4 = u + 1 := by rw [hq_u]; omega
    have h4M_lo : (4 * q + 1) * q * (q * q + (u + 1)) - 3 ≤ 4 * shannon1Mod4_M q := by
      dsimp only [shannon1Mod4_M]; rw [hqdiv]
      have := Nat.div_add_mod ((4 * q + 1) * q * (q * q + (u + 1))) 4
      have := Nat.mod_lt ((4 * q + 1) * q * (q * q + (u + 1))) (by decide : 0 < 4); omega
    have hge3 : 3 ≤ (4 * q + 1) * q * (q * q + (u + 1)) :=
      Nat.le_trans (by decide : 3 ≤ 3 * 1 * 1) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    have hgap : 4 * (4 * q * q + 5 * q + 1) ^ 4 < ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 5) ^ 4 := by
      have hsub : ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 5) ^ 4 + 3 * (4 * q + 5) ^ 4 =
          (4 * q + 1) * q * (q * q + (u + 1)) * (4 * q + 5) ^ 4 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hge3]
      have hid : (4 * q + 1) * q * (q * q + (u + 1)) * (4 * q + 5) ^ 4 =
          4 * (4 * q * q + 5 * q + 1) ^ 4 + 3 * (4 * q + 5) ^ 4 +
          (445448483 + 1829662715 * u + 3170504372 * u ^ 2 + 3014769536 * u ^ 3 +
           1702975488 * u ^ 4 + 572456960 * u ^ 5 + 106168320 * u ^ 6 + 8388608 * u ^ 7) := by
        rw [hq_u]; grind
      omega
    have hmul : ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 5) ^ 4 ≤
        4 * (shannon1Mod4_M q * (4 * q + 5) ^ 4) := by
      have := Nat.mul_le_mul_right ((4 * q + 5) ^ 4) h4M_lo; grind
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hgap hmul)

/-- Unified all-`n ≡ 1 (mod 4)` (`n ≥ 17`) `D = 8` Shannon closure derived directly from `shannon1Mod4_cover_all_q`. -/
theorem all_1mod4_d8_shannon_beats_hales (q : Nat) (hq : 4 ≤ q) :
    let n := 4 * q + 1
    let M := shannon1Mod4_M q
    let m := 2 * q
    HasCycleStrongPowIndep n 8 (M * n ^ 4) ∧
    (m * m + m / 2) ^ 4 < M * n ^ 4 := by
  obtain ⟨hM_pos, hcov⟩ := shannon1Mod4_cover_all_q q hq
  refine ⟨⟨cyclicQuotientEnc (4 * q + 1) (shannon1Mod4_M q) (by omega) hM_pos (shannon1Mod4_c q),
           cyclicQuotientEnc_indep (by omega) hM_pos (shannon1Mod4_c q) hcov⟩, ?_⟩
  have hm_val : (2 * q) * (2 * q) + (2 * q) / 2 = 4 * q * q + q := by
    have : (2 * q) / 2 = q := by omega
    rw [this]; grind
  rw [hm_val]
  let t := q / 4; let u := t - 1
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with hr0 | hr1 | hr2 | hr3
  · have hq_u : q = 4 * u + 4 := by dsimp only [u, t]; omega
    have h4M : 4 * shannon1Mod4_M q = (4 * q + 1) * q * (q * q + (u + 1)) := by
      dsimp only [shannon1Mod4_M]; rw [show q / 4 = u + 1 by rw [hq_u]; omega]
      exact Nat.mul_div_cancel' ⟨(4 * q + 1) * (u + 1) * (q * q + (u + 1)), by rw [hq_u]; grind⟩
    apply Nat.lt_of_mul_lt_mul_left (a := 4)
    have h4 : 4 * (shannon1Mod4_M q * (4 * q + 1) ^ 4) =
        (4 * q + 1) * q * (q * q + (u + 1)) * (4 * q + 1) ^ 4 := by rw [← h4M]; grind
    rw [h4, hq_u]
    have hid : (4 * (4 * u + 4) + 1) * (4 * u + 4) * ((4 * u + 4) * (4 * u + 4) + (u + 1)) *
          (4 * (4 * u + 4) + 1) ^ 4 =
        4 * (4 * (4 * u + 4) * (4 * u + 4) + (4 * u + 4)) ^ 4 +
        (11024772 + 74245256 * u + 214258820 * u ^ 2 + 343466368 * u ^ 3 +
         330315776 * u ^ 4 + 190578688 * u ^ 5 + 61079552 * u ^ 6 + 8388608 * u ^ 7) := by grind
    omega
  · have hq_u : q = 4 * u + 5 := by dsimp only [u, t]; omega
    have hqdiv : q / 4 = u + 1 := by rw [hq_u]; omega
    have h4M_lo : (4 * q + 1) * q * (q * q + (u + 1)) - 3 ≤ 4 * shannon1Mod4_M q := by
      dsimp only [shannon1Mod4_M]; rw [hqdiv]
      have := Nat.div_add_mod ((4 * q + 1) * q * (q * q + (u + 1))) 4
      have := Nat.mod_lt ((4 * q + 1) * q * (q * q + (u + 1))) (by decide : 0 < 4); omega
    have hge3 : 3 ≤ (4 * q + 1) * q * (q * q + (u + 1)) :=
      Nat.le_trans (by decide : 3 ≤ 3 * 1 * 1) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    have hgap : 4 * (4 * q * q + q) ^ 4 < ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 1) ^ 4 := by
      have hsub : ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 1) ^ 4 + 3 * (4 * q + 1) ^ 4 =
          (4 * q + 1) * q * (q * q + (u + 1)) * (4 * q + 1) ^ 4 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hge3]
      have hid : (4 * q + 1) * q * (q * q + (u + 1)) * (4 * q + 1) ^ 4 =
          4 * (4 * q * q + q) ^ 4 + 3 * (4 * q + 1) ^ 4 +
          (44147187 + 245203497 * u + 582030036 * u ^ 2 + 765808512 * u ^ 3 +
           603527168 * u ^ 4 + 285016064 * u ^ 5 + 74711040 * u ^ 6 + 8388608 * u ^ 7) := by
        rw [hq_u]; grind
      omega
    have hmul : ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 1) ^ 4 ≤
        4 * (shannon1Mod4_M q * (4 * q + 1) ^ 4) := by
      have := Nat.mul_le_mul_right ((4 * q + 1) ^ 4) h4M_lo; grind
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hgap hmul)
  · have hq_u : q = 4 * u + 6 := by dsimp only [u, t]; omega
    have hqdiv : q / 4 = u + 1 := by rw [hq_u]; omega
    have h4M_lo : (4 * q + 1) * q * (q * q + (u + 1)) - 3 ≤ 4 * shannon1Mod4_M q := by
      dsimp only [shannon1Mod4_M]; rw [hqdiv]
      have := Nat.div_add_mod ((4 * q + 1) * q * (q * q + (u + 1))) 4
      have := Nat.mod_lt ((4 * q + 1) * q * (q * q + (u + 1))) (by decide : 0 < 4); omega
    have hge3 : 3 ≤ (4 * q + 1) * q * (q * q + (u + 1)) :=
      Nat.le_trans (by decide : 3 ≤ 3 * 1 * 1) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    have hgap : 4 * (4 * q * q + q) ^ 4 < ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 1) ^ 4 := by
      have hsub : ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 1) ^ 4 + 3 * (4 * q + 1) ^ 4 =
          (4 * q + 1) * q * (q * q + (u + 1)) * (4 * q + 1) ^ 4 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hge3]
      have hid : (4 * q + 1) * q * (q * q + (u + 1)) * (4 * q + 1) ^ 4 =
          4 * (4 * q * q + q) ^ 4 + 3 * (4 * q + 1) ^ 4 +
          (141796875 + 666906250 * u + 1340542500 * u ^ 2 + 1493564800 * u ^ 3 +
           996538368 * u ^ 4 + 398327808 * u ^ 5 + 88342528 * u ^ 6 + 8388608 * u ^ 7) := by
        rw [hq_u]; grind
      omega
    have hmul : ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 1) ^ 4 ≤
        4 * (shannon1Mod4_M q * (4 * q + 1) ^ 4) := by
      have := Nat.mul_le_mul_right ((4 * q + 1) ^ 4) h4M_lo; grind
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hgap hmul)
  · have hq_u : q = 4 * u + 7 := by dsimp only [u, t]; omega
    have hqdiv : q / 4 = u + 1 := by rw [hq_u]; omega
    have h4M_lo : (4 * q + 1) * q * (q * q + (u + 1)) - 3 ≤ 4 * shannon1Mod4_M q := by
      dsimp only [shannon1Mod4_M]; rw [hqdiv]
      have := Nat.div_add_mod ((4 * q + 1) * q * (q * q + (u + 1))) 4
      have := Nat.mod_lt ((4 * q + 1) * q * (q * q + (u + 1))) (by decide : 0 < 4); omega
    have hge3 : 3 ≤ (4 * q + 1) * q * (q * q + (u + 1)) :=
      Nat.le_trans (by decide : 3 ≤ 3 * 1 * 1) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    have hgap : 4 * (4 * q * q + q) ^ 4 < ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 1) ^ 4 := by
      have hsub : ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 1) ^ 4 + 3 * (4 * q + 1) ^ 4 =
          (4 * q + 1) * q * (q * q + (u + 1)) * (4 * q + 1) ^ 4 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hge3]
      have hid : (4 * q + 1) * q * (q * q + (u + 1)) * (4 * q + 1) ^ 4 =
          4 * (4 * q * q + q) ^ 4 + 3 * (4 * q + 1) ^ 4 +
          (384053583 + 1568285867 * u + 2736159860 * u ^ 2 + 2645093248 * u ^ 3 +
           1530779648 * u ^ 4 + 530513920 * u ^ 5 + 101974016 * u ^ 6 + 8388608 * u ^ 7) := by
        rw [hq_u]; grind
      omega
    have hmul : ((4 * q + 1) * q * (q * q + (u + 1)) - 3) * (4 * q + 1) ^ 4 ≤
        4 * (shannon1Mod4_M q * (4 * q + 1) ^ 4) := by
      have := Nat.mul_le_mul_right ((4 * q + 1) ^ 4) h4M_lo; grind
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hgap hmul)

/-- **CROWN THEOREM 2E — 100% ALL-ODD-CYCLES (`N ≥ 17`) `D = 8` SHANNON CAPACITY CLOSURE:**
    Uniting `all_1mod4_d8_shannon_beats_hales` (`N ≡ 1 mod 4 ≥ 17`) and
    `all_3mod4_d8_shannon_beats_hales` (`N ≡ 3 mod 4 ≥ 19`), for **EVERY** odd cycle
    `C_{2m+1}` with `m ≥ 8` (`N = 2m + 1 ∈ {17, 19, 21, 23, 25, ...}` to `∞`):
    `∃ B, HasCycleStrongPowIndep (2m + 1) 8 B ∧ (m² + ⌊m/2⌋)⁴ < B`! -/
theorem all_odd_cycles_ge17_d8_shannon_beats_hales (m : Nat) (hm : 8 ≤ m) :
    ∃ B : Nat, HasCycleStrongPowIndep (2 * m + 1) 8 B ∧ (m * m + m / 2) ^ 4 < B := by
  by_cases hev : m % 2 = 0
  · let q := m / 2
    have hm_eq : m = 2 * q := by dsimp only [q]; omega
    have h1 := all_1mod4_d8_shannon_beats_hales q (by dsimp only [q]; omega)
    refine ⟨shannon1Mod4_M q * (4 * q + 1) ^ 4, ?_, ?_⟩
    · simpa [hm_eq, show 2 * (2 * q) + 1 = 4 * q + 1 by omega] using h1.1
    · simpa [hm_eq] using h1.2
  · let q := m / 2
    have hm_eq : m = 2 * q + 1 := by dsimp only [q]; omega
    have h3 := all_3mod4_d8_shannon_beats_hales q (by dsimp only [q]; omega)
    refine ⟨shannon3Mod4_O1_lb q, ?_, ?_⟩
    · simpa [hm_eq, show 2 * (2 * q + 1) + 1 = 4 * q + 3 by omega] using h3.1
    · simpa [hm_eq] using h3.2

/-! ### Section 7: 14/14 Strict Ahmed Sweep (`C_31..C_83`) & 13 New Records (`C_87..C_135`) in `O(1)` -/

private theorem record_from_O1 (q B : Nat) (hq : 4 ≤ q) (hle : B ≤ shannon3Mod4_O1_lb q) :
    HasCycleStrongPowIndep (4 * q + 3) 8 B :=
  hasCycleStrongPowIndep_le hle (shannon3Mod4_O1_indep q hq)

/-- **14/14 Strict Ahmed Sweep (`C_31, C_35, ..., C_83`):**
    Constructively certifies `HasCycleStrongPowIndep n 8 B` in `O(1)` kernel time with
    `B` STRICTLY beating every single `n ≡ 3 (mod 4)` entry of Mustafa Ahmed (`C_31..C_83`)! -/
theorem shannon_3mod4_ahmed_sweep_14_of_14 :
    HasCycleStrongPowIndep 31 8 3059137125 ∧ 3024345589 < 3059137125 ∧
    HasCycleStrongPowIndep 35 8 8270824452 ∧ 8039749278 < 8270824452 ∧
    HasCycleStrongPowIndep 39 8 19729118697 ∧ 19701410570 < 19729118697 ∧
    HasCycleStrongPowIndep 43 8 43243824375 ∧ 43079562226 < 43243824375 ∧
    HasCycleStrongPowIndep 47 8 88382752409 ∧ 87920249936 < 88382752409 ∧
    HasCycleStrongPowIndep 51 8 171555880041 ∧ 169335238766 < 171555880041 ∧
    HasCycleStrongPowIndep 55 8 314399007819 ∧ 314094712693 < 314399007819 ∧
    HasCycleStrongPowIndep 59 8 552209817926 ∧ 551045710214 < 552209817926 ∧
    HasCycleStrongPowIndep 63 8 934756216875 ∧ 931981887136 < 934756216875 ∧
    HasCycleStrongPowIndep 67 8 1537763769360 ∧ 1526352023167 < 1537763769360 ∧
    HasCycleStrongPowIndep 71 8 2447784437910 ∧ 2446229488636 < 2447784437910 ∧
    HasCycleStrongPowIndep 75 8 3798451344996 ∧ 3793352926364 < 3798451344996 ∧
    HasCycleStrongPowIndep 79 8 5761392801957 ∧ 5750492310226 < 5761392801957 ∧
    HasCycleStrongPowIndep 83 8 8582105165625 ∧ 8540892486036 < 8582105165625 :=
  ⟨record_from_O1 7 3059137125 (by decide) (by decide), by decide,
   record_from_O1 8 8270824452 (by decide) (by decide), by decide,
   record_from_O1 9 19729118697 (by decide) (by decide), by decide,
   record_from_O1 10 43243824375 (by decide) (by decide), by decide,
   record_from_O1 11 88382752409 (by decide) (by decide), by decide,
   record_from_O1 12 171555880041 (by decide) (by decide), by decide,
   record_from_O1 13 314399007819 (by decide) (by decide), by decide,
   record_from_O1 14 552209817926 (by decide) (by decide), by decide,
   record_from_O1 15 934756216875 (by decide) (by decide), by decide,
   record_from_O1 16 1537763769360 (by decide) (by decide), by decide,
   record_from_O1 17 2447784437910 (by decide) (by decide), by decide,
   record_from_O1 18 3798451344996 (by decide) (by decide), by decide,
   record_from_O1 19 5761392801957 (by decide) (by decide), by decide,
   record_from_O1 20 8582105165625 (by decide) (by decide), by decide⟩

/-- **13 Brand-New `n ≡ 3 (mod 4)` Records `C_87..C_135` (Shattering `424.4` Trillion at `C_135`!):** -/
theorem shannon_3mod4_new_records_c87_to_c135 :
    HasCycleStrongPowIndep 87 8 12513810958123 ∧
    HasCycleStrongPowIndep 91 8 17940360027789 ∧
    HasCycleStrongPowIndep 95 8 25324905164380 ∧
    HasCycleStrongPowIndep 99 8 35305320245796 ∧
    HasCycleStrongPowIndep 103 8 48488847986250 ∧
    HasCycleStrongPowIndep 107 8 65796037226777 ∧
    HasCycleStrongPowIndep 111 8 88286641184687 ∧
    HasCycleStrongPowIndep 115 8 117387452442897 ∧
    HasCycleStrongPowIndep 119 8 154366037757844 ∧
    HasCycleStrongPowIndep 123 8 201165214843750 ∧
    HasCycleStrongPowIndep 127 8 259942150258956 ∧
    HasCycleStrongPowIndep 131 8 333557551419456 ∧
    HasCycleStrongPowIndep 135 8 424400205554375 :=
  ⟨record_from_O1 21 12513810958123 (by decide) (by decide),
   record_from_O1 22 17940360027789 (by decide) (by decide),
   record_from_O1 23 25324905164380 (by decide) (by decide),
   record_from_O1 24 35305320245796 (by decide) (by decide),
   record_from_O1 25 48488847986250 (by decide) (by decide),
   record_from_O1 26 65796037226777 (by decide) (by decide),
   record_from_O1 27 88286641184687 (by decide) (by decide),
   record_from_O1 28 117387452442897 (by decide) (by decide),
   record_from_O1 29 154366037757844 (by decide) (by decide),
   record_from_O1 30 201165214843750 (by decide) (by decide),
   record_from_O1 31 259942150258956 (by decide) (by decide),
   record_from_O1 32 333557551419456 (by decide) (by decide),
   record_from_O1 33 424400205554375 (by decide) (by decide)⟩

/-- Non-vacuity & `C_19` / `C_23` boundary records + adversarial `C_5` control (`α(C_5) < 3`). -/
theorem shannon_boundary_and_adversarial :
    HasCycleStrongPowIndep 19 8 58724001 ∧ 54686256 < 58724001 ∧
    ¬ HasCycleStrongPowIndep 5 1 3 := by
  refine ⟨record_from_O1 4 58724001 (by decide) (by decide), by decide, ?_⟩
  rintro ⟨enc, hok⟩
  have ha := (enc ⟨0, by decide⟩ ⟨0, by decide⟩).isLt
  have hb := (enc ⟨1, by decide⟩ ⟨0, by decide⟩).isLt
  have hc := (enc ⟨2, by decide⟩ ⟨0, by decide⟩).isLt
  have h01 := hok ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h02 := hok ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have h12 := hok ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have n01 : ¬ CycleNear 5 (enc ⟨0, by decide⟩ ⟨0, by decide⟩) (enc ⟨1, by decide⟩ ⟨0, by decide⟩) :=
    fun h => h01 (fun t => by have : t = ⟨0, by decide⟩ := Fin.ext (by have := t.isLt; omega); rwa [this])
  have n02 : ¬ CycleNear 5 (enc ⟨0, by decide⟩ ⟨0, by decide⟩) (enc ⟨2, by decide⟩ ⟨0, by decide⟩) :=
    fun h => h02 (fun t => by have : t = ⟨0, by decide⟩ := Fin.ext (by have := t.isLt; omega); rwa [this])
  have n12 : ¬ CycleNear 5 (enc ⟨1, by decide⟩ ⟨0, by decide⟩) (enc ⟨2, by decide⟩ ⟨0, by decide⟩) :=
    fun h => h12 (fun t => by have : t = ⟨0, by decide⟩ := Fin.ext (by have := t.isLt; omega); rwa [this])
  unfold CycleNear at n01 n02 n12
  omega

end FrontierCrowns.ShannonAllOdd
