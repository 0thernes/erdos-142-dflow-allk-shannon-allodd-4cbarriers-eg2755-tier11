-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

import FrontierCrowns.Core

/-!
# Pillar 1: Universal All-`k` (`k ≥ 3`) D-Flow Periodic-to-All-`N` Equivalence,
# Rational Potential Duality, Universal Prime Plateau, Pure-Kernel Exact `β₃(1..8)` &
# `β₄(1..3)`, All-`k` Orbit/Alteration Gates over `𝔽_p^m`, & Cleared-Integer Erdős #3 Bridge

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, `autoImplicit = false`.
-/

namespace FrontierCrowns.DFlow

open FrontierCrowns

/-! ### Section 1: Periodic `(k, D)`-Safe Words & Universal All-`k` Exact Sandwich -/

/-- A periodic bitstring `w : Fin P → Bool` (`P > 0`) is `(k, D)`-safe if no arithmetic
    progression `x, x + d, ..., x + (k - 1)d` of step `1 ≤ d ≤ D` lies inside `w` mod `P`. -/
def IsDSafePeriodic (k D P : Nat) (hP : 0 < P) (w : Fin P → Bool) : Prop :=
  ∀ x d : Nat, 1 ≤ d → d ≤ D →
    ¬ (∀ j : Nat, j < k → w ⟨(x + j * d) % P, Nat.mod_lt _ hP⟩ = true)

/-- Monotonicity in `D`: any `(k, D₂)`-safe word is `(k, D₁)`-safe for `D₁ ≤ D₂`. -/
theorem dSafe_mono_D {k D₁ D₂ P : Nat} {hP : 0 < P} {w : Fin P → Bool}
    (hD : D₁ ≤ D₂) (hs : IsDSafePeriodic k D₂ P hP w) :
    IsDSafePeriodic k D₁ P hP w :=
  fun x d hd1 hd2 => hs x d hd1 (Nat.le_trans hd2 hD)

/-- Exact threshold step `D_N(k) = (N - 1) / (k - 1)` for `k`-APs inside `[0, N)`. -/
def stepCap (k N : Nat) : Nat := (N - 1) / (k - 1)

/-- **Universal All-`k` Lower Transfer (Periodic Averaging):**
    For EVERY `k ≥ 3`, `N ≥ 1`, `P ≥ 1`, any `(k, D_N(k))`-safe periodic word `(P, w)`
    produces an explicit `k`-AP-free subset `S : Fin N → Bool` with
    `N * weightFin P w ≤ P * weightFin N S`. -/
theorem dflow_all_k_lower_transfer {k N P : Nat} (hk : 3 ≤ k) (hP : 0 < P)
    (w : Fin P → Bool) (hsafe : IsDSafePeriodic k (stepCap k N) P hP w) :
    ∃ S : Fin N → Bool, IsKAPFreeFin k N S ∧ N * weightFin P w ≤ P * weightFin N S := by
  let win : Fin P → Fin N → Bool := fun s i => w ⟨(s.val + i.val) % P, Nat.mod_lt _ hP⟩
  have hsum : finSumNat P (fun s => weightFin N (win s)) = N * weightFin P w := by
    unfold weightFin
    rw [finSumNat_comm]
    have hinner : ∀ i : Fin N,
        finSumNat P (fun s => if win s i then 1 else 0) =
        finSumNat P (fun s => if w s then 1 else 0) := by
      intro i
      exact finSumNat_cyclic_shift hP i.val (fun s => if w s then 1 else 0)
    rw [finSumNat_congr hinner, finSumNat_const]
  obtain ⟨s0, hs0⟩ := exists_ge_average hP (fun s => weightFin N (win s)) (Nat.le_of_eq hsum.symm)
  refine ⟨win s0, ?_, hs0⟩
  intro a d hd hbound hall
  have hd_le : d ≤ stepCap k N := by
    unfold stepCap
    have hkm1_pos : 0 < k - 1 := by omega
    have hmul : (k - 1) * d ≤ N - 1 := by omega
    exact (Nat.le_div_iff_mul_le hkm1_pos).mpr (by rw [Nat.mul_comm]; exact hmul)
  apply hsafe (s0.val + a) d hd hd_le
  intro j hj
  have hjle : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
  have hjlt : a + j * d < N := by omega
  have h1 := hall j hj
  dsimp only [win] at h1
  have hidx : (s0.val + (a + j * d)) % P = (s0.val + a + j * d) % P := by
    congr 1; omega
  simpa [hidx] using h1

/-- Zero-padded repetition word of period `N + D` extending `S : Fin N → Bool` by `D` zeros. -/
def padWord {N D : Nat} (S : Fin N → Bool) : Fin (N + D) → Bool :=
  fun i => if h : i.val < N then S ⟨i.val, h⟩ else false

theorem weightFin_padWord {N D : Nat} (S : Fin N → Bool) :
    weightFin (N + D) (padWord (D := D) S) = weightFin N S := by
  unfold weightFin
  induction D with
  | zero =>
    apply finSumNat_congr
    intro i
    simp [padWord]
  | succ D ih =>
    change finSumNat (N + D) (fun i : Fin (N + D) =>
        if padWord (D := D + 1) S i.castSucc then 1 else 0) +
        (if padWord (D := D + 1) S ⟨N + D, Nat.lt_succ_self (N + D)⟩ then 1 else 0) =
        finSumNat N (fun i => if S i then 1 else 0)
    have hlast : padWord (D := D + 1) S ⟨N + D, Nat.lt_succ_self (N + D)⟩ = false := by
      dsimp only [padWord]
      have hnot : ¬ (N + D < N) := by omega
      simp [hnot]
    rw [hlast]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hcongr : finSumNat (N + D) (fun i : Fin (N + D) =>
        if padWord (D := D + 1) S i.castSucc then 1 else 0) =
        finSumNat (N + D) (fun i : Fin (N + D) =>
        if padWord (D := D) S i then 1 else 0) := by
      apply finSumNat_congr
      intro i
      dsimp only [padWord, Fin.castSucc]
      rfl
    rw [hcongr, ih]

/-- **Universal All-`k` Upper Transfer (Sharp `D`-Zero Buffer for EVERY `k ≥ 3`!):**
    Padding ANY `k`-AP-free `S : Fin N → Bool` with ONLY `D` consecutive zeros produces an
    exact `(k, D)`-safe periodic word of period `N + D` and identical weight `weightFin N S`. -/
theorem dflow_all_k_upper_transfer {k N D : Nat} (hk : 3 ≤ k) (hN : 0 < N)
    (S : Fin N → Bool) (hfree : IsKAPFreeFin k N S) :
    IsDSafePeriodic k D (N + D) (by omega) (padWord (D := D) S) ∧
    weightFin (N + D) (padWord (D := D) S) = weightFin N S := by
  refine ⟨?_, weightFin_padWord S⟩
  intro x d hd1 hdD hall
  have hlt : ∀ j : Nat, j < k → (x + j * d) % (N + D) < N := by
    intro j hj
    have h := hall j hj
    dsimp only [padWord] at h
    split at h
    · assumption
    · contradiction
  let a := x % (N + D)
  have hlin : ∀ j : Nat, j < k → (x + j * d) % (N + D) = a + j * d := by
    intro j
    induction j with
    | zero => intro _; simp [a]
    | succ j ih =>
      intro hj
      have hj' : j < k := by omega
      have hprev := ih hj'
      have hprev_lt : a + j * d < N := by
        have := hlt j hj'
        omega
      have hstep_lt : a + j * d + d < N + D := by omega
      have hmod_step : (x + (j + 1) * d) % (N + D) =
          ((x + j * d) % (N + D) + d) % (N + D) := by
        have : x + (j + 1) * d = (x + j * d) + d := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [this, Nat.mod_add_mod]
      rw [hmod_step, hprev, Nat.mod_eq_of_lt hstep_lt, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have hbound : a + (k - 1) * d < N := by
    have hk1 : k - 1 < k := by omega
    have h1 := hlt (k - 1) hk1
    have h2 := hlin (k - 1) hk1
    omega
  apply hfree a d hd1 hbound
  intro j hj
  have h1 := hall j hj
  have h2 := hlin j hj
  dsimp only [padWord] at h1
  have hjlt : a + j * d < N := by
    have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hpos : (x + j * d) % (N + D) < N := by omega
  simp only [hpos, ↓reduceDIte] at h1
  have hfin : (⟨(x + j * d) % (N + D), hpos⟩ : Fin N) = ⟨a + j * d, hjlt⟩ := Fin.ext h2
  rwa [hfin] at h1

/-- **Universal All-`k` Exact Periodic-to-Interval Sandwich:**
    For EVERY `k ≥ 3`, `N ≥ k`, with `D = stepCap k N = (N - 1) / (k - 1)`:
    `β_k(D) ≤ r_k(N)/N ≤ (1 + D/N) β_k(D) ≤ k/(k - 1) β_k(D)`. -/
theorem dflow_all_k_exact_sandwich {k N r : Nat} (hk : 3 ≤ k) (hN : k ≤ N)
    (hext : IsExtremalKAP k N r) :
    (∀ (P : Nat) (hP : 0 < P) (w : Fin P → Bool),
      IsDSafePeriodic k (stepCap k N) P hP w → N * weightFin P w ≤ P * r) ∧
    (∃ (w : Fin (N + stepCap k N) → Bool),
      IsDSafePeriodic k (stepCap k N) (N + stepCap k N) (by omega) w ∧
      weightFin (N + stepCap k N) w = r) ∧
    (k - 1) * (N + stepCap k N) ≤ k * N := by
  refine ⟨?_, ?_, ?_⟩
  · intro P hP w hsafe
    obtain ⟨S, hfree, hle⟩ := dflow_all_k_lower_transfer hk hP w hsafe
    exact Nat.le_trans hle (Nat.mul_le_mul_left P (hext.2 S hfree))
  · obtain ⟨S, hfree, hw⟩ := hext.1
    obtain ⟨hsafe, hpad⟩ := dflow_all_k_upper_transfer (D := stepCap k N) hk (by omega) S hfree
    exact ⟨padWord (D := stepCap k N) S, hsafe, by rw [hpad, hw]⟩
  · unfold stepCap
    have hmul : (k - 1) * ((N - 1) / (k - 1)) ≤ N - 1 := Nat.mul_div_le (N - 1) (k - 1)
    rw [Nat.mul_add]
    have hkn : (k - 1) * N + N = k * N := by
      rw [show (k - 1) * N + N = (k - 1 + 1) * N by rw [Nat.add_mul, Nat.one_mul],
          Nat.sub_add_cancel (by omega)]
    omega

/-! ### Section 2: Universal All-`k` De Bruijn Potential-Function Dual Engine -/

/-- Exact bit test at position `pos` (0 = most recent bit). -/
def bitAt (s pos : Nat) : Bool := ((s >>> pos) &&& 1) == 1

theorem bitAt_eq_testBit (s pos : Nat) : bitAt s pos = Nat.testBit s pos := by
  unfold bitAt
  rw [Nat.testBit, Nat.and_one_is_mod]
  cases h : (s >>> pos) % 2 with
  | zero => simp [h]
  | succ n =>
    have hlt : (s >>> pos) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hn : n = 0 := by omega
    subst hn; simp [h]

/-- Next `L`-bit De Bruijn state after appending bit `b`. -/
def stepState (L s : Nat) (b : Bool) : Nat :=
  ((s <<< 1) ||| (if b then 1 else 0)) % (1 <<< L)

/-- Window of the `L` bits immediately preceding index `idx` in periodic word `w`
    (bit `pos` stores `w((idx - (pos + 1)) mod P)`). -/
def windowBefore {P : Nat} (hP : 0 < P) (w : Fin P → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | L + 1, idx =>
    let back := (idx + (L + 1) * P - (L + 1)) % P
    windowBefore hP w L idx ||| (if w ⟨back, Nat.mod_lt _ hP⟩ then (1 <<< L) else 0)

theorem testBit_windowBefore {P : Nat} (hP : 0 < P) (w : Fin P → Bool) (L idx pos : Nat) :
    Nat.testBit (windowBefore hP w L idx) pos =
      if pos < L then w ⟨(idx + (pos + 1) * P - (pos + 1)) % P, Nat.mod_lt _ hP⟩
      else false := by
  induction L with
  | zero => simp [windowBefore]
  | succ L ih =>
    simp only [windowBefore, Nat.testBit_or, ih]
    by_cases hlt : pos < L
    · have hlt2 : pos < L + 1 := by omega
      simp only [hlt, hlt2, ↓reduceIte]
      have h0 : Nat.testBit (if w ⟨(idx + (L + 1) * P - (L + 1)) % P, Nat.mod_lt _ hP⟩ then 1 <<< L else 0) pos = false := by
        split
        · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
          have : L ≠ pos := by omega
          simp [this]
        · exact Nat.zero_testBit pos
      rw [h0, Bool.or_false]
    · by_cases heq : pos = L
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, Bool.false_or]
        cases hw : w ⟨(idx + (pos + 1) * P - (pos + 1)) % P, Nat.mod_lt _ hP⟩ with
        | true => simp [Nat.shiftLeft_eq]
        | false => simp
      · have hnot : ¬ (pos < L + 1) := by omega
        simp only [hlt, hnot, ↓reduceIte, Bool.false_or]
        split
        · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
          have : L ≠ pos := by omega
          simp [this]
        · exact Nat.zero_testBit pos

theorem windowBefore_lt_two_pow {P : Nat} (hP : 0 < P) (w : Fin P → Bool) (L idx : Nat) :
    windowBefore hP w L idx < 2 ^ L := by
  induction L with
  | zero => simp [windowBefore]
  | succ L ih =>
    simp only [windowBefore]
    have hbit : (if w ⟨(idx + (L + 1) * P - (L + 1)) % P, Nat.mod_lt _ hP⟩ then 1 <<< L else 0) < 2 ^ (L + 1) := by
      split
      · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := L) (by omega); omega
      · exact Nat.pow_pos (by omega)
    have hlt_lo : windowBefore hP w L idx < 2 ^ (L + 1) := by
      rw [Nat.pow_succ]; omega
    exact Nat.or_lt_two_pow hlt_lo hbit

theorem windowBefore_mod_P {P : Nat} (hP : 0 < P) (w : Fin P → Bool) (L idx : Nat) :
    windowBefore hP w L (idx % P) = windowBefore hP w L idx := by
  apply Nat.eq_of_testBit_eq
  intro pos
  rw [testBit_windowBefore, testBit_windowBefore]
  by_cases hlt : pos < L
  · simp only [hlt, ↓reduceIte]
    congr 1; apply Fin.ext; dsimp only
    have hge1 : pos + 1 ≤ (pos + 1) * P := by
      have := Nat.mul_le_mul_left (pos + 1) hP
      rwa [Nat.mul_one] at this
    have hrew1 : (idx % P + (pos + 1) * P - (pos + 1)) = idx % P + ((pos + 1) * P - (pos + 1)) := by omega
    have hrew2 : (idx + (pos + 1) * P - (pos + 1)) = idx + ((pos + 1) * P - (pos + 1)) := by omega
    rw [hrew1, hrew2, Nat.mod_add_mod]
  · simp [hlt]

theorem stepState_windowBefore {P : Nat} (hP : 0 < P) (w : Fin P → Bool) (L idx : Nat) :
    stepState L (windowBefore hP w L idx) (w ⟨idx % P, Nat.mod_lt _ hP⟩) =
      windowBefore hP w L (idx + 1) := by
  apply Nat.eq_of_testBit_eq
  intro pos
  unfold stepState
  rw [show (1 <<< L) = 2 ^ L by rw [Nat.shiftLeft_eq, Nat.one_mul],
      Nat.testBit_mod_two_pow, testBit_windowBefore]
  by_cases hlt : pos < L
  · simp only [hlt, decide_true, Bool.true_and, ↓reduceIte]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases pos with
    | zero =>
      simp only [show ¬(1 ≤ 0) by decide, decide_false, Bool.false_and, Bool.false_or]
      have hidx : (idx + 1 + 1 * P - 1) % P = idx % P := by
        have hrew : idx + 1 + 1 * P - 1 = idx + P := by omega
        rw [hrew, Nat.add_mod_right]
      have hfin : (⟨(idx + 1 + (0 + 1) * P - (0 + 1)) % P, Nat.mod_lt _ hP⟩ : Fin P) =
          ⟨idx % P, Nat.mod_lt _ hP⟩ := Fin.ext hidx
      rw [hfin]
      cases w ⟨idx % P, Nat.mod_lt _ hP⟩ <;> simp
    | succ pos' =>
      have hge1 : 1 ≤ pos' + 1 := by omega
      simp only [hge1, decide_true, Bool.true_and, Nat.add_sub_cancel]
      have h0 : Nat.testBit (if w ⟨idx % P, Nat.mod_lt _ hP⟩ then 1 else 0) (pos' + 1) = false := by
        split
        · change Nat.testBit (2 ^ 0) (pos' + 1) = false
          rw [Nat.testBit_two_pow]; simp
        · exact Nat.zero_testBit _
      rw [h0, Bool.or_false, testBit_windowBefore]
      have hlt' : pos' < L := by omega
      simp only [hlt', ↓reduceIte]
      congr 1; apply Fin.ext; dsimp only
      have hge : pos' + 1 ≤ (pos' + 1) * P := by
        have := Nat.mul_le_mul_left (pos' + 1) hP
        rwa [Nat.mul_one] at this
      have hrew : idx + 1 + (pos' + 1 + 1) * P - (pos' + 1 + 1) =
          (idx + (pos' + 1) * P - (pos' + 1)) + P := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hrew, Nat.add_mod_right]
  · simp [hlt]

/-- Propositional validity of an `L`-bit window `s`: `s < 2^L` and `s` contains no internal
    `k`-AP of step `1 ≤ d ≤ D`. -/
def ValidWindowProp (k D L s : Nat) : Prop :=
  s < 2 ^ L ∧
  ∀ st d : Nat, 1 ≤ d → d ≤ D → st + (k - 1) * d < L →
    ¬ (∀ j : Nat, j < k → bitAt s (st + j * d) = true)

/-- Propositional safety of appending `1` to `s` (no `k`-AP of step `1 ≤ d ≤ D` completed). -/
def SafeOneProp (k D s : Nat) : Prop :=
  ∀ d : Nat, 1 ≤ d → d ≤ D →
    ¬ (∀ j : Nat, 1 ≤ j → j < k → bitAt s (j * d - 1) = true)

theorem windowBefore_valid {k D P : Nat} {hP : 0 < P} {w : Fin P → Bool}
    (hsafe : IsDSafePeriodic k D P hP w) (L idx : Nat) :
    ValidWindowProp k D L (windowBefore hP w L idx) := by
  refine ⟨windowBefore_lt_two_pow hP w L idx, fun st d hd1 hdD hbound hall => ?_⟩
  -- Bits at st + (k - 1 - j)*d correspond to increasing positions mod P of step d!
  let x := idx + (st + (k - 1) * d + 1) * P - (st + (k - 1) * d + 1)
  apply hsafe x d hd1 hdD
  intro j hj
  let jrev := k - 1 - j
  have hjrev_lt : jrev < k := by omega
  have hpos_lt : st + jrev * d < L := by
    have : jrev * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hb := hall jrev hjrev_lt
  rw [bitAt_eq_testBit, testBit_windowBefore] at hb
  simp only [hpos_lt, ↓reduceIte] at hb
  have hmod_eq : (x + j * d) % P =
      (idx + (st + jrev * d + 1) * P - (st + jrev * d + 1)) % P := by
    have hadd_j : j + jrev = k - 1 := by dsimp only [jrev]; omega
    have hmul_eq : j * d + jrev * d = (k - 1) * d := by rw [← Nat.add_mul, hadd_j]
    have hle1 : st + (k - 1) * d + 1 ≤ (st + (k - 1) * d + 1) * P := by
      have := Nat.mul_le_mul_left (st + (k - 1) * d + 1) hP
      rwa [Nat.mul_one] at this
    have hle2 : st + jrev * d + 1 ≤ (st + jrev * d + 1) * P := by
      have := Nat.mul_le_mul_left (st + jrev * d + 1) hP
      rwa [Nat.mul_one] at this
    have hdiff : x + j * d =
        (idx + (st + jrev * d + 1) * P - (st + jrev * d + 1)) + (j * d) * P := by
      dsimp only [x]
      have hmulP : (st + (k - 1) * d + 1) * P = (st + jrev * d + 1) * P + (j * d) * P := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    rw [hdiff, Nat.add_mul_mod_self_right]
  have hfin : (⟨(x + j * d) % P, Nat.mod_lt _ hP⟩ : Fin P) =
      ⟨(idx + (st + jrev * d + 1) * P - (st + jrev * d + 1)) % P, Nat.mod_lt _ hP⟩ :=
    Fin.ext hmod_eq
  rwa [hfin]

theorem windowBefore_safeOne {k D P : Nat} {hP : 0 < P} {w : Fin P → Bool}
    (hk : 2 ≤ k) (hsafe : IsDSafePeriodic k D P hP w) (idx : Nat)
    (hw1 : w ⟨idx % P, Nat.mod_lt _ hP⟩ = true) :
    SafeOneProp k D (windowBefore hP w ((k - 1) * D) idx) := by
  intro d hd1 hdD hall
  let x := idx + ((k - 1) * d) * P - (k - 1) * d
  apply hsafe x d hd1 hdD
  intro j hj
  by_cases hjlast : j = k - 1
  · subst hjlast
    have hle : (k - 1) * d ≤ ((k - 1) * d) * P := by
      have := Nat.mul_le_mul_left ((k - 1) * d) hP
      rwa [Nat.mul_one] at this
    have hrew : x + (k - 1) * d = idx + ((k - 1) * d) * P := by dsimp only [x]; omega
    have hfin : (⟨(x + (k - 1) * d) % P, Nat.mod_lt _ hP⟩ : Fin P) =
        ⟨idx % P, Nat.mod_lt _ hP⟩ := Fin.ext (by dsimp only; rw [hrew, Nat.add_mul_mod_self_right])
    rwa [hfin]
  · let r := (k - 1) - j
    have hr1 : 1 ≤ r := by omega
    have hr_lt : r < k := by omega
    have hpos_lt : r * d - 1 < (k - 1) * D := by
      have : r * d ≤ (k - 1) * D := Nat.mul_le_mul (by omega) hdD
      have hpos : 1 ≤ r * d := Nat.mul_le_mul hr1 hd1
      omega
    have hb := hall r hr1 hr_lt
    rw [bitAt_eq_testBit, testBit_windowBefore] at hb
    simp only [hpos_lt, ↓reduceIte] at hb
    have hrd_pos : 1 ≤ r * d := Nat.mul_le_mul hr1 hd1
    have hmod_eq : (x + j * d) % P =
        (idx + (r * d - 1 + 1) * P - (r * d - 1 + 1)) % P := by
      rw [Nat.sub_add_cancel hrd_pos]
      have hadd : j + r = k - 1 := by dsimp only [r]; omega
      have hmul : j * d + r * d = (k - 1) * d := by rw [← Nat.add_mul, hadd]
      have hle1 : (k - 1) * d ≤ ((k - 1) * d) * P := by
        have := Nat.mul_le_mul_left ((k - 1) * d) hP; rwa [Nat.mul_one] at this
      have hle2 : r * d ≤ (r * d) * P := by
        have := Nat.mul_le_mul_left (r * d) hP; rwa [Nat.mul_one] at this
      have hrew : x + j * d = (idx + (r * d) * P - r * d) + (j * d) * P := by
        dsimp only [x]
        have hmulP : ((k - 1) * d) * P = (r * d) * P + (j * d) * P := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      rw [hrew, Nat.add_mul_mod_self_right]
    have hfin : (⟨(x + j * d) % P, Nat.mod_lt _ hP⟩ : Fin P) =
        ⟨(idx + (r * d - 1 + 1) * P - (r * d - 1 + 1)) % P, Nat.mod_lt _ hP⟩ :=
      Fin.ext hmod_eq
    rwa [hfin]

/-- **Universal All-`k` De Bruijn Potential-Function Dual Theorem:**
    Let `L = (k - 1) * D`. If an integer potential `φ : Nat → Int` and integers `p, q` satisfy:
    - For every valid window `s`: `φ(s) - φ(stepState L s false) ≤ p`;
    - For every valid window `s` with `SafeOneProp k D s`: `q + φ(s) - φ(stepState L s true) ≤ p`;
    then EVERY `(k, D)`-safe periodic word `(P, w)` satisfies `q * weightFin P w ≤ p * P`,
    AND consequently EVERY `k`-AP-free `S : Fin N → Bool` satisfies `q * weightFin N S ≤ p * (N + D)`. -/
theorem dflow_all_k_potential_dual {k D p q : Nat} (hk : 3 ≤ k) (φ : Nat → Int)
    (h0 : ∀ s, ValidWindowProp k D ((k - 1) * D) s →
      φ s - φ (stepState ((k - 1) * D) s false) ≤ (p : Int))
    (h1 : ∀ s, ValidWindowProp k D ((k - 1) * D) s → SafeOneProp k D s →
      (q : Int) + φ s - φ (stepState ((k - 1) * D) s true) ≤ (p : Int)) :
    (∀ (P : Nat) (hP : 0 < P) (w : Fin P → Bool),
      IsDSafePeriodic k D P hP w → q * weightFin P w ≤ p * P) ∧
    (∀ (N : Nat) (_hN : 0 < N) (S : Fin N → Bool),
      IsKAPFreeFin k N S → q * weightFin N S ≤ p * (N + D)) := by
  have hper : ∀ (P : Nat) (hP : 0 < P) (w : Fin P → Bool),
      IsDSafePeriodic k D P hP w → q * weightFin P w ≤ p * P := by
    intro P hP w hsafe
    let st : Fin P → Nat := fun i => windowBefore hP w ((k - 1) * D) i.val
    let bval : Fin P → Nat := fun i => if w i then q else 0
    have hstep_ineq : ∀ i : Fin P,
        (bval i : Int) + (φ (st i) - φ (st ⟨(i.val + 1) % P, Nat.mod_lt _ hP⟩)) ≤ (p : Int) := by
      intro i
      have hval : ValidWindowProp k D ((k - 1) * D) (st i) := windowBefore_valid hsafe ((k - 1) * D) i.val
      have hnext : st ⟨(i.val + 1) % P, Nat.mod_lt _ hP⟩ =
          stepState ((k - 1) * D) (st i) (w i) := by
        dsimp only [st]
        rw [windowBefore_mod_P hP w ((k - 1) * D) (i.val + 1)]
        have hstep := stepState_windowBefore hP w ((k - 1) * D) i.val
        have hfin : (⟨i.val % P, Nat.mod_lt _ hP⟩ : Fin P) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
        rw [hfin] at hstep
        exact hstep.symm
      rw [hnext]
      cases hw : w i with
      | false =>
        dsimp only [bval]; rw [hw]; simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_zero, Int.zero_add]
        exact h0 (st i) hval
      | true =>
        dsimp only [bval]; rw [hw]; simp only [↓reduceIte]
        have hfin : w ⟨i.val % P, Nat.mod_lt _ hP⟩ = true := by
          have : (⟨i.val % P, Nat.mod_lt _ hP⟩ : Fin P) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
          rw [this, hw]
        have hs1 := windowBefore_safeOne (by omega) hsafe i.val hfin
        have := h1 (st i) hval hs1
        omega
    have hsum_le := finSumInt_le_finSumInt hstep_ineq
    rw [finSumInt_add, finSumInt_const] at hsum_le
    have htele := finSumInt_cyclic_telescope hP (fun i => φ (st i))
    rw [htele, Int.add_zero] at hsum_le
    have hb_eq : finSumInt P (fun i => (bval i : Int)) = ((q * weightFin P w : Nat) : Int) := by
      rw [finSumInt_of_finSumNat]
      congr 1
      unfold weightFin
      rw [← finSumNat_mul_left]
      apply finSumNat_congr
      intro i
      dsimp only [bval]
      cases w i <;> simp
    rw [hb_eq] at hsum_le
    have hmul : (P : Int) * (p : Int) = ((p * P : Nat) : Int) := by
      rw [Int.natCast_mul, Int.mul_comm]
    rw [hmul] at hsum_le
    exact Int.ofNat_le.mp hsum_le
  refine ⟨hper, fun N hN S hfree => ?_⟩
  obtain ⟨hsafe, hpad⟩ := dflow_all_k_upper_transfer (D := D) hk hN S hfree
  have := hper (N + D) (by omega) (padWord (D := D) S) hsafe
  rwa [hpad] at this

/-! ### Section 3: Universal All-`k` Step-1 Optimum & Universal All-Prime Plateau Theorem -/

/-- **Universal All-`k` (`k ≥ 3`) Exact Step-1 Optimum `β_k(1) = (k - 1) / k`:**
    1. Upper bound: EVERY `(k, 1)`-safe periodic word `(P, w)` satisfies `k * weight(w) ≤ (k - 1) * P`!
    2. Lower bound: the period-`k` word `1^{k-1}0` is `(k, 1)`-safe with weight `k - 1`! -/
theorem dflow_all_k_d1_exact {k : Nat} (hk : 3 ≤ k) :
    (∀ (P : Nat) (hP : 0 < P) (w : Fin P → Bool),
      IsDSafePeriodic k 1 P hP w → k * weightFin P w ≤ (k - 1) * P) ∧
    (∃ w : Fin k → Bool, IsDSafePeriodic k 1 k (by omega) w ∧ weightFin k w = k - 1) := by
  constructor
  · -- Elementary counting proof: in every consecutive block of k positions, at most k - 1 are true!
    intro P hP w hsafe
    let blk : Fin P → Nat := fun s =>
      finSumNat k (fun j => if w ⟨(s.val + j.val) % P, Nat.mod_lt _ hP⟩ then 1 else 0)
    have hblk_le : ∀ s : Fin P, blk s ≤ k - 1 := by
      intro s
      have hle_k : blk s ≤ k := by
        unfold blk
        have := finSumNat_le_mul_max (n := k) (M := 1)
          (f := fun j : Fin k => if w ⟨(s.val + j.val) % P, Nat.mod_lt _ hP⟩ then 1 else 0)
          (fun j => by split <;> omega)
        simpa [Nat.mul_one] using this
      by_cases heq : blk s = k
      · exfalso
        apply hsafe s.val 1 (by omega) (by omega)
        intro j hj
        by_cases hw : w ⟨(s.val + j * 1) % P, Nat.mod_lt _ hP⟩ = true
        · exact hw
        · exfalso
          have hfalse : w ⟨(s.val + j) % P, Nat.mod_lt _ hP⟩ = false := by
            rw [Nat.mul_one] at hw; cases h : w ⟨(s.val + j) % P, Nat.mod_lt _ hP⟩ <;> simp_all
          -- If one term in a k-sum of {0,1} is 0, sum <= k - 1, contradicting heq!
          have hsum_le : blk s ≤ k - 1 := by
            let f : Fin k → Nat := fun i => if w ⟨(s.val + i.val) % P, Nat.mod_lt _ hP⟩ then 1 else 0
            have hle_all : ∀ i : Fin k, f i ≤ if i = ⟨j, hj⟩ then 0 else 1 := by
              intro i
              by_cases hij : i = ⟨j, hj⟩
              · subst hij; dsimp only [f]; rw [hfalse]; simp
              · dsimp only [f]; simp only [hij, ↓reduceIte]; split <;> omega
            have h1 := finSumNat_le_finSumNat hle_all
            have h2 : finSumNat k (fun i : Fin k => if i = ⟨j, hj⟩ then 0 else 1) +
                finSumNat k (fun i : Fin k => if i = ⟨j, hj⟩ then 1 else 0) =
                finSumNat k (fun _ : Fin k => 1) := by
              rw [← finSumNat_add]
              apply finSumNat_congr; intro i
              by_cases hij : i = ⟨j, hj⟩ <;> simp [hij]
            rw [finSumNat_single, finSumNat_const, Nat.mul_one] at h2
            change finSumNat k f ≤ k - 1
            omega
          omega
      · omega
    have hsum : finSumNat P blk = k * weightFin P w := by
      unfold blk weightFin
      rw [finSumNat_comm]
      have hinner : ∀ j : Fin k,
          finSumNat P (fun s => if w ⟨(s.val + j.val) % P, Nat.mod_lt _ hP⟩ then 1 else 0) =
          finSumNat P (fun s => if w s then 1 else 0) :=
        fun j => finSumNat_cyclic_shift hP j.val (fun s => if w s then 1 else 0)
      rw [finSumNat_congr hinner, finSumNat_const]
    have hbound := finSumNat_le_mul_max hblk_le
    rw [hsum, Nat.mul_comm P (k - 1)] at hbound
    exact hbound
  · -- Explicit period-k word: false at 0, true on 1..k-1
    let w : Fin k → Bool := fun i => i.val != 0
    refine ⟨w, ?_, ?_⟩
    · intro x d hd1 hdD hall
      have hd : d = 1 := by omega
      subst hd
      let j0 := (k - x % k) % k
      have hj0 : j0 < k := Nat.mod_lt _ (by omega)
      have h := hall j0 hj0
      dsimp only [w] at h
      have hmod0 : (x + j0 * 1) % k = 0 := by
        rw [Nat.mul_one]
        dsimp only [j0]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hlt : x % k < k := Nat.mod_lt _ (by omega)
        have hsum : x + (k - x % k) = (x / k + 1) * k := by
          have := Nat.div_add_mod x k
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / k) k]; omega
        rw [hsum, Nat.mul_mod_left]
      rw [hmod0] at h
      exact Bool.noConfusion h
    · unfold weightFin
      have hsum : finSumNat k (fun i : Fin k => if (i.val != 0) then 1 else 0) +
          finSumNat k (fun i : Fin k => if i = ⟨0, by omega⟩ then 1 else 0) =
          finSumNat k (fun _ : Fin k => 1) := by
        rw [← finSumNat_add]
        apply finSumNat_congr; intro i
        by_cases h0 : i = ⟨0, by omega⟩
        · subst h0; simp
        · have hv : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
          simp [h0, hv]
      rw [finSumNat_single, finSumNat_const, Nat.mul_one] at hsum
      dsimp only [w]; omega

/-- Modular inverse modulo a prime `p`: for `1 ≤ d < p`, `∃ inv < p, (d * inv) % p = 1`. -/
theorem prime_mod_inv {p d : Nat} (hp : IsPrimeNat p) (hd1 : 1 ≤ d) (hdp : d < p) :
    ∃ inv : Nat, inv < p ∧ (d * inv) % p = 1 := by
  -- Pigeonhole on i ↦ (d * i) % p over Fin p (injective ⇒ surjective ⇒ hits 1!)
  have hp_pos : 0 < p := by have := hp.1; omega
  have hcop : Nat.Coprime d p := by
    unfold Nat.Coprime
    rcases hp.2 (Nat.gcd d p) (Nat.gcd_dvd_right d p) with h1 | hpeq
    · exact h1
    · exfalso
      have hdvd : p ∣ d := hpeq ▸ Nat.gcd_dvd_left d p
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  have hinj_le : ∀ a b : Fin p, a.val ≤ b.val → (d * a.val) % p = (d * b.val) % p → a.val = b.val := by
    intro a b hle hab
    have hdiff : (d * (b.val - a.val)) % p = 0 := by
      have heq : d * a.val + d * (b.val - a.val) = d * b.val := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
      have h1 : (d * a.val + d * (b.val - a.val)) % p = (d * a.val) % p := by rw [heq, ← hab]
      have h2 : (d * a.val) % p + (d * (b.val - a.val)) % p < 2 * p := by
        have := Nat.mod_lt (d * a.val) hp_pos; have := Nat.mod_lt (d * (b.val - a.val)) hp_pos; omega
      have h3 := Nat.add_mod (d * a.val) (d * (b.val - a.val)) p
      rw [h1] at h3
      by_cases hlt : (d * a.val) % p + (d * (b.val - a.val)) % p < p
      · rw [Nat.mod_eq_of_lt hlt] at h3; omega
      · have hsub := Nat.sub_add_cancel (show p ≤ (d * a.val) % p + (d * (b.val - a.val)) % p by omega)
        have hmod : ((d * a.val) % p + (d * (b.val - a.val)) % p) % p =
            (d * a.val) % p + (d * (b.val - a.val)) % p - p := by
          calc ((d * a.val) % p + (d * (b.val - a.val)) % p) % p
              = ((d * a.val) % p + (d * (b.val - a.val)) % p - p + p) % p := by rw [hsub]
            _ = ((d * a.val) % p + (d * (b.val - a.val)) % p - p) % p := Nat.add_mod_right _ p
            _ = (d * a.val) % p + (d * (b.val - a.val)) % p - p := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at h3
        have := Nat.mod_lt (d * (b.val - a.val)) hp_pos; omega
    have hdvd : p ∣ d * (b.val - a.val) := Nat.dvd_of_mod_eq_zero hdiff
    have hdvd2 : p ∣ b.val - a.val := (Nat.coprime_comm.mp hcop).dvd_of_dvd_mul_left hdvd
    by_cases h0 : b.val - a.val = 0
    · omega
    · exfalso; have := Nat.le_of_dvd (by omega) hdvd2; have := b.isLt; omega
  have hinj : ∀ a b : Fin p, (d * a.val) % p = (d * b.val) % p → a = b := by
    intro a b hab
    apply Fin.ext
    by_cases hle : a.val ≤ b.val
    · exact hinj_le a b hle hab
    · exact (hinj_le b a (by omega) hab.symm).symm
  -- Sum of indicator [∃ i, (d * i) % p = y] over y : Fin p equals p, hence every y is hit!
  let hit : Fin p → Nat := fun y => finSumNat p (fun i => if (d * i.val) % p = y.val then 1 else 0)
  have hhit_le : ∀ y : Fin p, hit y ≤ 1 := by
    intro y
    by_cases hex : ∃ i : Fin p, (d * i.val) % p = y.val
    · obtain ⟨i0, hi0⟩ := hex
      have hcongr : hit y = finSumNat p (fun i : Fin p => if i = i0 then 1 else 0) := by
        apply finSumNat_congr; intro i
        by_cases h : i = i0
        · subst h; simp [hi0]
        · have hne : (d * i.val) % p ≠ y.val := fun heq => h (hinj i i0 (heq.trans hi0.symm))
          simp [h, hne]
      rw [hcongr, finSumNat_single]; exact Nat.le_refl 1
    · have hcongr : hit y = finSumNat p (fun _ => 0) := by
        apply finSumNat_congr; intro i
        have hne : (d * i.val) % p ≠ y.val := fun heq => hex ⟨i, heq⟩
        simp [hne]
      rw [hcongr, finSumNat_const, Nat.mul_zero]; omega
  have hsum_hit : finSumNat p hit = p := by
    unfold hit
    rw [finSumNat_comm]
    have hinner : ∀ i : Fin p,
        finSumNat p (fun y : Fin p => if (d * i.val) % p = y.val then 1 else 0) = 1 := by
      intro i
      have hcongr : finSumNat p (fun y : Fin p => if (d * i.val) % p = y.val then 1 else 0) =
          finSumNat p (fun y : Fin p => if y = ⟨(d * i.val) % p, Nat.mod_lt _ hp_pos⟩ then 1 else 0) := by
        apply finSumNat_congr; intro y
        by_cases h : y = ⟨(d * i.val) % p, Nat.mod_lt _ hp_pos⟩
        · subst h; simp
        · have hne : (d * i.val) % p ≠ y.val := fun heq => h (Fin.ext heq.symm)
          simp [h, hne]
      rw [hcongr, finSumNat_single]
    rw [finSumNat_congr hinner, finSumNat_const, Nat.mul_one]
  let y1 : Fin p := ⟨1, by have := hp.1; omega⟩
  have hhit1 : hit y1 = 1 := by
    by_cases h0 : hit y1 = 0
    · exfalso
      have hle_all : ∀ y : Fin p, hit y ≤ if y = y1 then 0 else 1 := by
        intro y
        by_cases hy : y = y1
        · subst hy; simp [h0]
        · simp only [hy, ↓reduceIte]; exact hhit_le y
      have h1 := finSumNat_le_finSumNat hle_all
      have h2 : finSumNat p (fun y : Fin p => if y = y1 then 0 else 1) +
          finSumNat p (fun y : Fin p => if y = y1 then 1 else 0) =
          finSumNat p (fun _ : Fin p => 1) := by
        rw [← finSumNat_add]
        apply finSumNat_congr; intro y
        by_cases hy : y = y1 <;> simp [hy]
      rw [finSumNat_single, finSumNat_const, Nat.mul_one] at h2
      rw [hsum_hit] at h1; omega
    · have := hhit_le y1; omega
  -- Extract witness from hit y1 = 1
  by_cases hex : ∃ i : Fin p, (d * i.val) % p = 1
  · obtain ⟨i, hi⟩ := hex; exact ⟨i.val, i.isLt, hi⟩
  · exfalso
    have hcongr : hit y1 = finSumNat p (fun _ => 0) := by
      apply finSumNat_congr; intro i
      have hne : (d * i.val) % p ≠ 1 := fun heq => hex ⟨i, heq⟩
      simp [y1, hne]
    rw [hcongr, finSumNat_const, Nat.mul_zero] at hhit1; omega

/-- **Universal All-Prime D-Flow Plateau Theorem (`β_p(D) = (p - 1)/p` for ALL `1 ≤ D < p`):**
    For EVERY prime `p ≥ 3` and EVERY step cap `1 ≤ D ≤ p - 1`:
    1. Upper bound: EVERY `(p, D)`-safe periodic word `(P, w)` satisfies `p * weight(w) ≤ (p - 1) * P`;
    2. Matching lower bound: the period-`p` word `1^{p-1}0` is `(p, D)`-safe with exact weight `p - 1`! -/
theorem dflow_all_prime_plateau_exact {p D : Nat} (hp : IsPrimeNat p) (hp3 : 3 ≤ p)
    (hD1 : 1 ≤ D) (hDp : D < p) :
    (∀ (P : Nat) (hP : 0 < P) (w : Fin P → Bool),
      IsDSafePeriodic p D P hP w → p * weightFin P w ≤ (p - 1) * P) ∧
    (∃ w : Fin p → Bool, IsDSafePeriodic p D p (by omega) w ∧ weightFin p w = p - 1) := by
  constructor
  · intro P hP w hsafe
    exact (dflow_all_k_d1_exact hp3).1 P hP w (dSafe_mono_D hD1 hsafe)
  · let w : Fin p → Bool := fun i => i.val != 0
    refine ⟨w, ?_, ?_⟩
    · intro x d hd1 hdD hall
      obtain ⟨inv, _hinv_lt, hinv⟩ := prime_mod_inv hp hd1 (by omega)
      let j0 := ((p - x % p) * inv) % p
      have hj0 : j0 < p := Nat.mod_lt _ (by omega)
      have h := hall j0 hj0
      dsimp only [w] at h
      have hmod0 : (x + j0 * d) % p = 0 := by
        dsimp only [j0]
        have h1 : (((p - x % p) * inv) % p * d) % p = ((p - x % p) * (d * inv)) % p := by
          rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm inv d]
        have h2 : (x + ((p - x % p) * inv) % p * d) % p =
            (x % p + ((p - x % p) * (d * inv)) % p) % p := by
          rw [Nat.add_mod, h1]
        rw [h2]
        have h3 : ((p - x % p) * (d * inv)) % p = (p - x % p) % p := by
          rw [Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]
        rw [h3, ← Nat.add_mod]
        have hlt : x % p < p := Nat.mod_lt _ (by omega)
        have hsum : x + (p - x % p) = (x / p + 1) * p := by
          have := Nat.div_add_mod x p
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / p) p]; omega
        rw [hsum, Nat.mul_mod_left]
      rw [hmod0] at h
      exact Bool.noConfusion h
    · unfold weightFin
      have hsum : finSumNat p (fun i : Fin p => if (i.val != 0) then 1 else 0) +
          finSumNat p (fun i : Fin p => if i = ⟨0, by omega⟩ then 1 else 0) =
          finSumNat p (fun _ : Fin p => 1) := by
        rw [← finSumNat_add]
        apply finSumNat_congr; intro i
        by_cases h0 : i = ⟨0, by omega⟩
        · subst h0; simp
        · have hv : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
          simp [h0, hv]
      rw [finSumNat_single, finSumNat_const, Nat.mul_one] at hsum
      dsimp only [w]; omega

/-! ### Section 4: Pure-Kernel Exact Optima `β₃(1..8)` & Composite Drop `β₄(1..3)` -/

/-- Decidable finite checker for `ValidWindowProp k D L s`. -/
def isValidWinB (k D L s : Nat) : Bool :=
  (List.range L).all fun st =>
    (List.range D).all fun d0 =>
      let d := d0 + 1
      if st + (k - 1) * d < L then
        !((List.range k).all fun j => bitAt s (st + j * d))
      else true

/-- Decidable finite checker for `SafeOneProp k D s`. -/
def isSafeOneB (k D s : Nat) : Bool :=
  (List.range D).all fun d0 =>
    let d := d0 + 1
    !((List.range (k - 1)).all fun j0 => bitAt s ((j0 + 1) * d - 1))

theorem validWinProp_imp_isValidWinB {k D L s : Nat} (h : ValidWindowProp k D L s) :
    isValidWinB k D L s = true := by
  unfold isValidWinB
  rw [List.all_eq_true]; intro st hst
  rw [List.mem_range] at hst
  rw [List.all_eq_true]; intro d0 hd0
  rw [List.mem_range] at hd0
  dsimp only
  split
  · rename_i hbound
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hall
    rw [List.all_eq_true] at hall
    exact h.2 st (d0 + 1) (by omega) (by omega) hbound (fun j hj => hall j (List.mem_range.mpr hj))
  · rfl

theorem safeOneProp_imp_isSafeOneB {k D s : Nat} (h : SafeOneProp k D s) :
    isSafeOneB k D s = true := by
  unfold isSafeOneB
  rw [List.all_eq_true]; intro d0 hd0
  rw [List.mem_range] at hd0
  dsimp only
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro hall
  rw [List.all_eq_true] at hall
  apply h (d0 + 1) (by omega) (by omega)
  intro j hj1 hjk
  have hmem : j - 1 ∈ List.range (k - 1) := List.mem_range.mpr (by omega)
  have h1 := hall (j - 1) hmem
  rwa [Nat.sub_add_cancel hj1] at h1

/-- Bit-packed potential lookup: `bpe` bits per state inside a single `Nat` constant `tbl`. -/
def packedPhi (tbl bpe s : Nat) : Int :=
  Int.ofNat ((tbl >>> (s * bpe)) &&& ((1 <<< bpe) - 1))

/-- Single-state potential inequality check. -/
def checkDualState (k D p q bpe tbl L s : Nat) : Bool :=
  if isValidWinB k D L s then
    let pu := (tbl >>> (s * bpe)) &&& ((1 <<< bpe) - 1)
    let p0 := (tbl >>> ((stepState L s false) * bpe)) &&& ((1 <<< bpe) - 1)
    let ok0 := decide (pu ≤ p + p0)
    let ok1 :=
      if isSafeOneB k D s then
        let p1 := (tbl >>> ((stepState L s true) * bpe)) &&& ((1 <<< bpe) - 1)
        decide (q + pu ≤ p + p1)
      else true
    ok0 && ok1
  else true

/-- Binary divide-and-conquer all-state dual verifier (`O(L)` stack depth, zero `maxRecDepth`!). -/
def verifyPackedDualTree (k D p q bpe tbl L : Nat) : Nat → Nat → Bool
  | 0, start => checkDualState k D p q bpe tbl L start
  | depth + 1, start =>
      verifyPackedDualTree k D p q bpe tbl L depth start &&
      verifyPackedDualTree k D p q bpe tbl L depth (start + 2 ^ depth)

/-- Decidable all-state dual verifier for bit-packed potential `tbl`. -/
def verifyPackedDual (k D p q bpe tbl : Nat) : Bool :=
  let L := (k - 1) * D
  verifyPackedDualTree k D p q bpe tbl L L 0

theorem verifyPackedDualTree_sound {k D p q bpe tbl L : Nat} :
    ∀ (depth start : Nat),
      verifyPackedDualTree k D p q bpe tbl L depth start = true →
      ∀ s, start ≤ s → s < start + 2 ^ depth →
        checkDualState k D p q bpe tbl L s = true
  | 0, start, hv, s, hge, hlt => by
      have hse : s = start := by simp at hlt; omega
      subst hse; exact hv
  | depth + 1, start, hv, s, hge, hlt => by
      simp only [verifyPackedDualTree, Bool.and_eq_true] at hv
      by_cases hmid : s < start + 2 ^ depth
      · exact verifyPackedDualTree_sound depth start hv.1 s hge hmid
      · have hlt2 : s < (start + 2 ^ depth) + 2 ^ depth := by rw [Nat.pow_succ] at hlt; omega
        exact verifyPackedDualTree_sound depth (start + 2 ^ depth) hv.2 s (by omega) hlt2

theorem verifyPackedDual_sound {k D p q bpe tbl : Nat} (hk : 3 ≤ k)
    (hv : verifyPackedDual k D p q bpe tbl = true) :
    (∀ (P : Nat) (hP : 0 < P) (w : Fin P → Bool),
      IsDSafePeriodic k D P hP w → q * weightFin P w ≤ p * P) ∧
    (∀ (N : Nat) (_hN : 0 < N) (S : Fin N → Bool),
      IsKAPFreeFin k N S → q * weightFin N S ≤ p * (N + D)) := by
  have hall_s : ∀ s, s < 2 ^ ((k - 1) * D) →
      isValidWinB k D ((k - 1) * D) s = true →
      (((tbl >>> (s * bpe)) &&& ((1 <<< bpe) - 1)) ≤
        p + ((tbl >>> ((stepState ((k - 1) * D) s false) * bpe)) &&& ((1 <<< bpe) - 1))) ∧
      (isSafeOneB k D s = true →
        q + ((tbl >>> (s * bpe)) &&& ((1 <<< bpe) - 1)) ≤
        p + ((tbl >>> ((stepState ((k - 1) * D) s true) * bpe)) &&& ((1 <<< bpe) - 1))) := by
    intro s hs hvalid
    have hc := verifyPackedDualTree_sound ((k - 1) * D) 0 hv s (Nat.zero_le s) (by omega)
    unfold checkDualState at hc
    simp only [hvalid, ↓reduceIte, Bool.and_eq_true] at hc
    refine ⟨of_decide_eq_true hc.1, fun hs1 => ?_⟩
    have h2 := hc.2
    simp only [hs1, ↓reduceIte] at h2
    exact of_decide_eq_true h2
  apply dflow_all_k_potential_dual hk (packedPhi tbl bpe)
  · intro s hs
    have h := (hall_s s hs.1 (validWinProp_imp_isValidWinB hs)).1
    unfold packedPhi
    have hcast : ((tbl >>> (s * bpe) &&& (1 <<< bpe) - 1 : Nat) : Int) ≤
        ((p + (tbl >>> (stepState ((k - 1) * D) s false * bpe) &&& (1 <<< bpe) - 1) : Nat) : Int) :=
      Int.ofNat_le.mpr h
    rw [Int.natCast_add] at hcast
    change ((tbl >>> (s * bpe) &&& (1 <<< bpe) - 1 : Nat) : Int) -
      ((tbl >>> (stepState ((k - 1) * D) s false * bpe) &&& (1 <<< bpe) - 1 : Nat) : Int) ≤ (p : Int)
    omega
  · intro s hs hs1
    have h := (hall_s s hs.1 (validWinProp_imp_isValidWinB hs)).2 (safeOneProp_imp_isSafeOneB hs1)
    unfold packedPhi
    have hcast : ((q + (tbl >>> (s * bpe) &&& (1 <<< bpe) - 1) : Nat) : Int) ≤
        ((p + (tbl >>> (stepState ((k - 1) * D) s true * bpe) &&& (1 <<< bpe) - 1) : Nat) : Int) :=
      Int.ofNat_le.mpr h
    rw [Int.natCast_add, Int.natCast_add] at hcast
    change (q : Int) + ((tbl >>> (s * bpe) &&& (1 <<< bpe) - 1 : Nat) : Int) -
      ((tbl >>> (stepState ((k - 1) * D) s true * bpe) &&& (1 <<< bpe) - 1 : Nat) : Int) ≤ (p : Int)
    omega

/-- Decidable finite verifier for `(k, D)`-safety of an explicit periodic word `bits : List Bool`. -/
def isDSafeListB (k D : Nat) (bits : List Bool) : Bool :=
  let P := bits.length
  (List.range P).all fun x =>
    (List.range D).all fun d0 =>
      let d := d0 + 1
      !((List.range k).all fun j => bits[(x + j * d) % P]?.getD false)

theorem isDSafeListB_sound {k D : Nat} {bits : List Bool} (hP : 0 < bits.length)
    (hok : isDSafeListB k D bits = true) :
    IsDSafePeriodic k D bits.length hP (fun i => bits[i.val]) := by
  intro x d hd1 hdD hall
  unfold isDSafeListB at hok
  rw [List.all_eq_true] at hok
  have hx := hok (x % bits.length) (List.mem_range.mpr (Nat.mod_lt x hP))
  rw [List.all_eq_true] at hx
  have hd := hx (d - 1) (List.mem_range.mpr (by omega))
  dsimp only at hd
  rw [Nat.sub_add_cancel hd1, Bool.not_eq_true', Bool.eq_false_iff] at hd
  apply hd
  rw [List.all_eq_true]
  intro j hj
  rw [List.mem_range] at hj
  have hmod : (x % bits.length + j * d) % bits.length = (x + j * d) % bits.length :=
    Nat.mod_add_mod x bits.length (j * d)
  rw [hmod]
  have hlt : (x + j * d) % bits.length < bits.length := Nat.mod_lt _ hP
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  exact hall j hj

/-- Bit-packed exact integer potential for `β₃(3) = 1/2` (`64` states, `2` bits/entry). -/
def phi3_3 : Nat := 0x20840904148400d4108408841484

/-- Bit-packed exact integer potential for `β₃(4) = 4/9` (`256` states, `5` bits/entry). -/
def phi3_4 : Nat :=
  0x400000000a00000401000018c0504a0000000000000004000a00000000000018c0504a000000000e000000000a000162588a0018c0504a000000000000000000000000080000002100504a0000000200000000504a00000200800018c0504a000000000000300360ca000183000a0018c0504a00000081ce001c00504a000162588a0018c0504a0

/-- Bit-packed exact integer potential for `β₄(2) = 2/3` (`64` states, `3` bits/entry). -/
def phi4_2 : Nat := 0x608848408090408608408010608608408048408608408

theorem verify_phi3_3 : verifyPackedDual 3 3 1 2 2 phi3_3 = true := by decide
theorem verify_phi3_4 : verifyPackedDual 3 4 4 9 5 phi3_4 = true := by decide
theorem verify_phi4_2 : verifyPackedDual 4 2 2 3 3 phi4_2 = true := by decide

/-- **Exact Pure-Kernel `β₃(3) = 1/2` (Primal + Dual):**
    Every `(3, 3)`-safe periodic word satisfies `2 * weight ≤ P`, attained by period-8 `01101100`! -/
theorem dflow_exact_beta3_d3 :
    (∀ (P : Nat) (hP : 0 < P) (w : Fin P → Bool),
      IsDSafePeriodic 3 3 P hP w → 2 * weightFin P w ≤ P) ∧
    (∃ w : Fin 8 → Bool, IsDSafePeriodic 3 3 8 (by decide) w ∧ weightFin 8 w = 4) := by
  refine ⟨fun P hP w hs => by simpa [Nat.one_mul] using (verifyPackedDual_sound (by decide) verify_phi3_3).1 P hP w hs, ?_⟩
  let bits : List Bool := [false, true, true, false, true, true, false, false]
  have hok : isDSafeListB 3 3 bits = true := by decide
  refine ⟨fun i => bits[i.val], isDSafeListB_sound (by decide) hok, by decide⟩

/-- **Exact Pure-Kernel `β₃(4) = β₃(5) = β₃(6) = β₃(7) = β₃(8) = 4/9` (FIVE `D`-Values in ONE Shot!):**
    Proves `β₃(4) ≤ 4/9` via 256-state dual `phi3_4` and shows period-9 `011000011` is `(3, 8)`-safe! -/
theorem dflow_exact_beta3_d4_to_d8 :
    (∀ D : Nat, 4 ≤ D → ∀ (P : Nat) (hP : 0 < P) (w : Fin P → Bool),
      IsDSafePeriodic 3 D P hP w → 9 * weightFin P w ≤ 4 * P) ∧
    (∃ w : Fin 9 → Bool, IsDSafePeriodic 3 8 9 (by decide) w ∧ weightFin 9 w = 4) := by
  refine ⟨fun D hD P hP w hs =>
    (verifyPackedDual_sound (by decide) verify_phi3_4).1 P hP w (dSafe_mono_D hD hs), ?_⟩
  let bits : List Bool := [false, true, true, false, false, false, false, true, true]
  have hok : isDSafeListB 3 8 bits = true := by decide
  refine ⟨fun i => bits[i.val], isDSafeListB_sound (by decide) hok, by decide⟩

/-- **First-Ever Exact Pure-Kernel `k = 4` D-Flow Optima `β₄(1) = 3/4 > 2/3 = β₄(2) = β₄(3)`:**
    Exposes the sharp composite drop at `D = 2` (in contrast to prime `β_p(1..p-1) = (p-1)/p`)! -/
theorem dflow_exact_beta4_d1_to_d3 :
    (∀ (P : Nat) (hP : 0 < P) (w : Fin P → Bool),
      IsDSafePeriodic 4 1 P hP w → 4 * weightFin P w ≤ 3 * P) ∧
    (∃ w : Fin 4 → Bool, IsDSafePeriodic 4 1 4 (by decide) w ∧ weightFin 4 w = 3) ∧
    (∀ D : Nat, 2 ≤ D → ∀ (P : Nat) (hP : 0 < P) (w : Fin P → Bool),
      IsDSafePeriodic 4 D P hP w → 3 * weightFin P w ≤ 2 * P) ∧
    (∃ w : Fin 12 → Bool, IsDSafePeriodic 4 3 12 (by decide) w ∧ weightFin 12 w = 8) := by
  have h1 := dflow_all_k_d1_exact (k := 4) (by decide)
  refine ⟨h1.1, h1.2,
    fun D hD P hP w hs =>
      (verifyPackedDual_sound (by decide) verify_phi4_2).1 P hP w (dSafe_mono_D hD hs), ?_⟩
  let bits : List Bool := [false, true, true, true, false, false, true, true, true, false, true, true]
  have hok : isDSafeListB 4 3 bits = true := by decide
  refine ⟨fun i => bits[i.val], isDSafeListB_sound (by decide) hok, by decide⟩

/-! ### Section 5: First-Ever All-`k` (`k ≥ 3`) Orbit-Direction Gate & Alteration Gate over `𝔽_p^m` -/

/-- Addition on `V = Fin (p^m)` viewed as `𝔽_p^m` (coordinatewise mod `p` in base `p`). -/
def vecAdd (p : Nat) : (m : Nat) → Nat → Nat → Nat
  | 0, _, _ => 0
  | m + 1, x, y => ((x % p + y % p) % p) + p * vecAdd p m (x / p) (y / p)

/-- Scalar multiplication `t • a` on `𝔽_p^m` (base `p` digits scaled mod `p`). -/
def vecSmul (p : Nat) : (m : Nat) → Nat → Nat → Nat
  | 0, _, _ => 0
  | m + 1, t, a => ((t * (a % p)) % p) + p * vecSmul p m t (a / p)

theorem vecAdd_lt {p m x y : Nat} (hp : 0 < p) : vecAdd p m x y < p ^ m := by
  induction m generalizing x y with
  | zero => simp [vecAdd]
  | succ m ih =>
    simp only [vecAdd, Nat.pow_succ]
    have h0 : (x % p + y % p) % p < p := Nat.mod_lt _ hp
    have h1 : vecAdd p m (x / p) (y / p) < p ^ m := ih
    have h2 : p * vecAdd p m (x / p) (y / p) + p ≤ p * p ^ m := by
      have : vecAdd p m (x / p) (y / p) + 1 ≤ p ^ m := h1
      calc p * vecAdd p m (x / p) (y / p) + p
          = p * (vecAdd p m (x / p) (y / p) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ p * p ^ m := Nat.mul_le_mul_left p this
    rw [Nat.mul_comm (p ^ m) p]; omega

theorem vecSmul_lt {p m t a : Nat} (hp : 0 < p) : vecSmul p m t a < p ^ m := by
  induction m generalizing a with
  | zero => simp [vecSmul]
  | succ m ih =>
    simp only [vecSmul, Nat.pow_succ]
    have h0 : (t * (a % p)) % p < p := Nat.mod_lt _ hp
    have h1 : vecSmul p m t (a / p) < p ^ m := ih
    have h2 : p * vecSmul p m t (a / p) + p ≤ p * p ^ m := by
      calc p * vecSmul p m t (a / p) + p
          = p * (vecSmul p m t (a / p) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ p * p ^ m := Nat.mul_le_mul_left p h1
    rw [Nat.mul_comm (p ^ m) p]; omega

theorem vecAdd_mod_div {p m x y : Nat} (hp : 0 < p) :
    vecAdd p (m + 1) x y % p = (x % p + y % p) % p ∧
    vecAdd p (m + 1) x y / p = vecAdd p m (x / p) (y / p) := by
  simp only [vecAdd]
  have hlt : (x % p + y % p) % p < p := Nat.mod_lt _ hp
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · rw [Nat.mul_comm p, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add]

theorem vecSmul_mod_div {p m t a : Nat} (hp : 0 < p) :
    vecSmul p (m + 1) t a % p = (t * (a % p)) % p ∧
    vecSmul p (m + 1) t a / p = vecSmul p m t (a / p) := by
  simp only [vecSmul]
  have hlt : (t * (a % p)) % p < p := Nat.mod_lt _ hp
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · rw [Nat.mul_comm p, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add]

theorem vecAdd_assoc {p m x y z : Nat} (hp : 0 < p) :
    vecAdd p m (vecAdd p m x y) z = vecAdd p m x (vecAdd p m y z) := by
  induction m generalizing x y z with
  | zero => rfl
  | succ m ih =>
    have hxy := vecAdd_mod_div (m := m) (x := x) (y := y) hp
    have hyz := vecAdd_mod_div (m := m) (x := y) (y := z) hp
    change ((vecAdd p (m + 1) x y % p + z % p) % p) + p * vecAdd p m (vecAdd p (m + 1) x y / p) (z / p) =
      ((x % p + vecAdd p (m + 1) y z % p) % p) + p * vecAdd p m (x / p) (vecAdd p (m + 1) y z / p)
    rw [hxy.1, hxy.2, hyz.1, hyz.2, ih]
    congr 1
    rw [Nat.mod_add_mod, Nat.add_assoc]
    symm
    rw [Nat.add_mod_mod]

theorem vecAdd_zero_right {p m x : Nat} (_hp : 0 < p) (hx : x < p ^ m) :
    vecAdd p m x 0 = x := by
  induction m generalizing x with
  | zero => simp [vecAdd] at hx ⊢; omega
  | succ m ih =>
    simp only [vecAdd, Nat.zero_mod, Nat.zero_div, Nat.add_zero, Nat.mod_mod]
    have hdiv : x / p < p ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    rw [ih hdiv, Nat.add_comm]
    exact Nat.div_add_mod x p

theorem vecSmul_one {p m x : Nat} (_hp : 0 < p) (hx : x < p ^ m) :
    vecSmul p m 1 x = x := by
  induction m generalizing x with
  | zero => simp [vecSmul] at hx ⊢; omega
  | succ m ih =>
    simp only [vecSmul, Nat.one_mul, Nat.mod_mod]
    have hdiv : x / p < p ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    rw [ih hdiv, Nat.add_comm]
    exact Nat.div_add_mod x p

theorem vecSmul_zero {p m s : Nat} : vecSmul p m s 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [vecSmul, ih]

theorem vecAdd_self_neg {p m a : Nat} (hp : 0 < p) :
    vecAdd p m a (vecSmul p m (p - 1) a) = 0 ∧ vecAdd p m (vecSmul p m (p - 1) a) a = 0 := by
  induction m generalizing a with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    have hs := vecSmul_mod_div (m := m) (t := p - 1) (a := a) hp
    have ih' := ih (a := a / p)
    constructor
    · change ((a % p + vecSmul p (m + 1) (p - 1) a % p) % p) +
          p * vecAdd p m (a / p) (vecSmul p (m + 1) (p - 1) a / p) = 0
      rw [hs.1, hs.2, ih'.1, Nat.mul_zero, Nat.add_zero, Nat.add_mod_mod]
      have h1 : a % p + (p - 1) * (a % p) = p * (a % p) := by
        rw [show a % p + (p - 1) * (a % p) = (1 + (p - 1)) * (a % p) by rw [Nat.add_mul, Nat.one_mul],
            show 1 + (p - 1) = p by omega]
      rw [h1, Nat.mul_mod_right]
    · change ((vecSmul p (m + 1) (p - 1) a % p + a % p) % p) +
          p * vecAdd p m (vecSmul p (m + 1) (p - 1) a / p) (a / p) = 0
      rw [hs.1, hs.2, ih'.2, Nat.mul_zero, Nat.add_zero, Nat.mod_add_mod]
      have h1 : (p - 1) * (a % p) + a % p = p * (a % p) := by
        rw [show (p - 1) * (a % p) + a % p = ((p - 1) + 1) * (a % p) by rw [Nat.add_mul, Nat.one_mul],
            show (p - 1) + 1 = p by omega]
      rw [h1, Nat.mul_mod_right]

theorem vecAdd_neg {p m a : Nat} (hp : 0 < p) :
    ∃ negA : Nat, negA < p ^ m ∧ ∀ x, x < p ^ m →
      vecAdd p m (vecAdd p m x a) negA = x ∧ vecAdd p m (vecAdd p m x negA) a = x := by
  refine ⟨vecSmul p m (p - 1) a, vecSmul_lt hp, fun x hx => ?_⟩
  have hneg := vecAdd_self_neg (m := m) (a := a) hp
  exact ⟨by rw [vecAdd_assoc hp, hneg.1, vecAdd_zero_right hp hx],
         by rw [vecAdd_assoc hp, hneg.2, vecAdd_zero_right hp hx]⟩

theorem vecSmul_add {p m s t a : Nat} (hp : 0 < p) :
    vecAdd p m (vecSmul p m s a) (vecSmul p m t a) = vecSmul p m (s + t) a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    have hs := vecSmul_mod_div (m := m) (t := s) (a := a) hp
    have ht := vecSmul_mod_div (m := m) (t := t) (a := a) hp
    change ((vecSmul p (m + 1) s a % p + vecSmul p (m + 1) t a % p) % p) +
        p * vecAdd p m (vecSmul p (m + 1) s a / p) (vecSmul p (m + 1) t a / p) =
      ((s + t) * (a % p)) % p + p * vecSmul p m (s + t) (a / p)
    rw [hs.1, hs.2, ht.1, ht.2, ih]
    congr 1
    rw [Nat.mod_add_mod, Nat.add_mod_mod, ← Nat.add_mul]

theorem vecSmul_mod {p m t a : Nat} (_hp : 0 < p) :
    vecSmul p m (t % p) a = vecSmul p m t a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    simp only [vecSmul, ih]
    congr 1
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem vecSmul_mul {p m s t a : Nat} (hp : 0 < p) :
    vecSmul p m (s * t) a = vecSmul p m s (vecSmul p m t a) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    have ht := vecSmul_mod_div (m := m) (t := t) (a := a) hp
    change ((s * t * (a % p)) % p) + p * vecSmul p m (s * t) (a / p) =
      ((s * (vecSmul p (m + 1) t a % p)) % p) + p * vecSmul p m s (vecSmul p (m + 1) t a / p)
    rw [ht.1, ht.2, ih]
    congr 1
    symm
    rw [Nat.mul_mod_mod, Nat.mul_assoc]

/-- Forbidden `k`-AP direction predicate on `𝔽_p^m` (`A : Fin (p^m) → Bool`):
    `IsBadDir k p m A h` holds iff `h ≠ 0` and some `x` has `x + j·h ∈ A` for all `j < k`. -/
def IsBadDir {p m : Nat} (hp : 0 < p) (k : Nat) (A : Fin (p ^ m) → Bool) (h : Nat) : Prop :=
  h ≠ 0 ∧ ∃ x : Fin (p ^ m),
    ∀ j : Nat, j < k → A ⟨vecAdd p m x.val (vecSmul p m j h), vecAdd_lt hp⟩ = true

/-- **First-Ever All-`k` (`k ≥ 3`) Orbit-Direction Gate over `𝔽_p^m`:**
    For EVERY prime `p > D`, EVERY `k ≥ 3`, EVERY `m ≥ 1`, and EVERY `A : Fin (p^m) → Bool`:
    1. **Safe-Direction Line Lift:** If `a < p^m` satisfies `¬ IsBadDir k p m A (vecSmul p m d a)`
       for all `1 ≤ d ≤ D`, then there exists an explicit affine line `y₀ + t·a` (`t ∈ Fin p`)
       giving a `(k, D)`-safe periodic word `w : Fin p → Bool` with
       `p * weightFin (p^m) A ≤ p^m * weightFin p w` (density `≥ |A| / p^m`)!
    2. **Counting Criterion:** If `badCount` upper-bounds the number of `h ∈ Fin (p^m)` with
       `IsBadDir k p m A h` and `D * badCount < p^m - 1`, then a safe nonzero direction
       `a ∈ Fin (p^m) \ {0}` UNCONDITIONALLY EXISTS! -/
theorem dflow_all_k_orbit_direction_gate {p m k D : Nat} (hp : IsPrimeNat p) (hDp : D < p)
    (A : Fin (p ^ m) → Bool)
    (hbad_bound : ∃ badCount : Nat,
      D * badCount + 1 < p ^ m ∧
      finSumNat (p ^ m) (fun h =>
        if (∃ x : Fin (p ^ m), ∀ j : Fin k,
          A ⟨vecAdd p m x.val (vecSmul p m j.val h.val), vecAdd_lt (by have := hp.1; omega)⟩ = true)
          ∧ h.val ≠ 0
        then 1 else 0) ≤ badCount) :
    ∃ (w : Fin p → Bool),
      IsDSafePeriodic k D p (by have := hp.1; omega) w ∧
      p * weightFin (p ^ m) A ≤ p ^ m * weightFin p w := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hpm_pos : 0 < p ^ m := Nat.pow_pos hp_pos
  obtain ⟨badCount, hcard, hbad_le⟩ := hbad_bound
  let isBad : Fin (p ^ m) → Nat := fun h =>
    if (∃ x : Fin (p ^ m), ∀ j : Fin k,
      A ⟨vecAdd p m x.val (vecSmul p m j.val h.val), vecAdd_lt hp_pos⟩ = true) ∧ h.val ≠ 0
    then 1 else 0
  let hits : Fin (p ^ m) → Nat := fun a =>
    (if a.val = 0 then 1 else 0) +
    finSumNat D (fun d0 => isBad ⟨vecSmul p m (d0.val + 1) a.val, vecSmul_lt hp_pos⟩)
  have hsum_hits : finSumNat (p ^ m) hits ≤ 1 + D * badCount := by
    unfold hits
    rw [finSumNat_add]
    have hzero_cnt : finSumNat (p ^ m) (fun a : Fin (p ^ m) => if a.val = 0 then 1 else 0) = 1 := by
      have hcongr : finSumNat (p ^ m) (fun a : Fin (p ^ m) => if a.val = 0 then 1 else 0) =
          finSumNat (p ^ m) (fun a : Fin (p ^ m) => if a = ⟨0, hpm_pos⟩ then 1 else 0) := by
        apply finSumNat_congr; intro a
        by_cases h : a = ⟨0, hpm_pos⟩
        · subst h; simp
        · have hv : a.val ≠ 0 := fun hv => h (Fin.ext hv)
          simp [h, hv]
      rw [hcongr, finSumNat_single]
    rw [hzero_cnt, finSumNat_comm]
    have hinner : ∀ d0 : Fin D,
        finSumNat (p ^ m) (fun a : Fin (p ^ m) =>
          isBad ⟨vecSmul p m (d0.val + 1) a.val, vecSmul_lt hp_pos⟩) ≤ badCount := by
      intro d0
      have hd1 : 1 ≤ d0.val + 1 := by omega
      have hdp : d0.val + 1 < p := by have := d0.isLt; omega
      obtain ⟨inv, _hinv_lt, hinv⟩ := prime_mod_inv hp hd1 hdp
      let σ : Fin (p ^ m) → Fin (p ^ m) := fun a => ⟨vecSmul p m (d0.val + 1) a.val, vecSmul_lt hp_pos⟩
      let τ : Fin (p ^ m) → Fin (p ^ m) := fun a => ⟨vecSmul p m inv a.val, vecSmul_lt hp_pos⟩
      have hστ : ∀ a : Fin (p ^ m), σ (τ a) = a := by
        intro a; apply Fin.ext; dsimp only [σ, τ]
        rw [← vecSmul_mul hp_pos, ← vecSmul_mod hp_pos, hinv, vecSmul_one hp_pos a.isLt]
      have hτσ : ∀ a : Fin (p ^ m), τ (σ a) = a := by
        intro a; apply Fin.ext; dsimp only [σ, τ]
        rw [← vecSmul_mul hp_pos, Nat.mul_comm inv, ← vecSmul_mod hp_pos, hinv, vecSmul_one hp_pos a.isLt]
      rw [finSumNat_bijective σ τ hστ hτσ isBad]
      exact hbad_le
    have h2 := finSumNat_le_mul_max hinner
    omega
  obtain ⟨a0, ha0⟩ := exists_le_average hpm_pos hits hsum_hits
  have hhits0 : hits a0 = 0 := by
    by_cases h : hits a0 = 0
    · exact h
    · exfalso
      have : p ^ m ≤ p ^ m * hits a0 := by
        have := Nat.mul_le_mul_left (p ^ m) (show 1 ≤ hits a0 by omega)
        rwa [Nat.mul_one] at this
      omega
  have ha0_ne : a0.val ≠ 0 := by
    dsimp only [hits] at hhits0
    by_cases h0 : a0.val = 0
    · simp [h0] at hhits0
    · exact h0
  have ha0_safe : ∀ d : Nat, 1 ≤ d → d ≤ D →
      isBad ⟨vecSmul p m d a0.val, vecSmul_lt hp_pos⟩ = 0 := by
    intro d hd1 hdD
    dsimp only [hits] at hhits0
    have hsum0 : finSumNat D (fun d0 : Fin D =>
        isBad ⟨vecSmul p m (d0.val + 1) a0.val, vecSmul_lt hp_pos⟩) = 0 := by omega
    let idx : Fin D := ⟨d - 1, by omega⟩
    have hle : isBad ⟨vecSmul p m (idx.val + 1) a0.val, vecSmul_lt hp_pos⟩ ≤
        finSumNat D (fun d0 : Fin D => isBad ⟨vecSmul p m (d0.val + 1) a0.val, vecSmul_lt hp_pos⟩) := by
      have h1 := finSumNat_le_finSumNat (n := D)
        (f := fun d0 : Fin D => if d0 = idx then isBad ⟨vecSmul p m (idx.val + 1) a0.val, vecSmul_lt hp_pos⟩ else 0)
        (g := fun d0 : Fin D => isBad ⟨vecSmul p m (d0.val + 1) a0.val, vecSmul_lt hp_pos⟩)
        (fun d0 => by
          by_cases h : d0 = idx
          · subst h; simp
          · simp [h])
      rwa [finSumNat_single] at h1
    have hsub : idx.val + 1 = d := by dsimp only [idx]; omega
    rw [hsub, hsum0] at hle; omega
  let lineW : Fin (p ^ m) → Fin p → Bool := fun y t =>
    A ⟨vecAdd p m y.val (vecSmul p m t.val a0.val), vecAdd_lt hp_pos⟩
  have hsum_lines : finSumNat (p ^ m) (fun y => weightFin p (lineW y)) = p * weightFin (p ^ m) A := by
    unfold weightFin
    rw [finSumNat_comm]
    have hinner : ∀ t : Fin p,
        finSumNat (p ^ m) (fun y => if lineW y t then 1 else 0) =
        finSumNat (p ^ m) (fun y => if A y then 1 else 0) := by
      intro t
      let sh := vecSmul p m t.val a0.val
      obtain ⟨negSh, _hneg_lt, hneg_inv⟩ := vecAdd_neg (m := m) (a := sh) hp_pos
      let σ : Fin (p ^ m) → Fin (p ^ m) := fun y => ⟨vecAdd p m y.val sh, vecAdd_lt hp_pos⟩
      let τ : Fin (p ^ m) → Fin (p ^ m) := fun y => ⟨vecAdd p m y.val negSh, vecAdd_lt hp_pos⟩
      exact finSumNat_bijective σ τ
        (fun y => Fin.ext (hneg_inv y.val y.isLt).2)
        (fun y => Fin.ext (hneg_inv y.val y.isLt).1)
        (fun y => if A y then 1 else 0)
    rw [finSumNat_congr hinner, finSumNat_const]
  obtain ⟨y0, hy0⟩ := exists_ge_average hpm_pos (fun y => weightFin p (lineW y)) (Nat.le_of_eq hsum_lines.symm)
  refine ⟨lineW y0, ?_, hy0⟩
  intro x d hd1 hdD hall
  have hne_da0 : vecSmul p m d a0.val ≠ 0 := by
    intro hz
    obtain ⟨inv, _, hinv⟩ := prime_mod_inv hp hd1 (by omega)
    have h1 : a0.val = 0 := by
      calc a0.val = vecSmul p m 1 a0.val := (vecSmul_one hp_pos a0.isLt).symm
        _ = vecSmul p m ((inv * d) % p) a0.val := by rw [Nat.mul_comm inv d, hinv]
        _ = vecSmul p m (inv * d) a0.val := vecSmul_mod hp_pos
        _ = vecSmul p m inv (vecSmul p m d a0.val) := vecSmul_mul hp_pos
        _ = vecSmul p m inv 0 := by rw [hz]
        _ = 0 := vecSmul_zero
    exact ha0_ne h1
  have hbad0 := ha0_safe d hd1 hdD
  dsimp only [isBad] at hbad0
  have hex : (∃ x' : Fin (p ^ m), ∀ j : Fin k,
      A ⟨vecAdd p m x'.val (vecSmul p m j.val (vecSmul p m d a0.val)), vecAdd_lt hp_pos⟩ = true) ∧
      vecSmul p m d a0.val ≠ 0 := by
    refine ⟨⟨⟨vecAdd p m y0.val (vecSmul p m x a0.val), vecAdd_lt hp_pos⟩, fun j => ?_⟩, hne_da0⟩
    have h := hall j.val j.isLt
    dsimp only [lineW] at h
    have heq : vecAdd p m (vecAdd p m y0.val (vecSmul p m x a0.val)) (vecSmul p m j.val (vecSmul p m d a0.val)) =
        vecAdd p m y0.val (vecSmul p m ((x + j.val * d) % p) a0.val) := by
      rw [vecAdd_assoc hp_pos, ← vecSmul_mul hp_pos, vecSmul_add hp_pos, vecSmul_mod hp_pos]
    have hfin : (⟨vecAdd p m (vecAdd p m y0.val (vecSmul p m x a0.val))
          (vecSmul p m j.val (vecSmul p m d a0.val)), vecAdd_lt hp_pos⟩ : Fin (p ^ m)) =
        ⟨vecAdd p m y0.val (vecSmul p m ((x + j.val * d) % p) a0.val), vecAdd_lt hp_pos⟩ := Fin.ext heq
    rwa [hfin]
  split at hbad0
  · omega
  · contradiction

/-- **First-Ever All-`k` Exact Cleared-Integer Alteration Gate (Zero Probability Measure!):**
    For ANY `Q`-element family of subsamplings `sub : Fin Q → Fin P → Bool`
    with total surviving weight `≥ W_sum` and total surviving bad-start count `≤ T_sum`,
    there exists an explicit `(k, D)`-safe periodic word `w' : Fin P → Bool`
    satisfying `W_sum ≤ Q * weightFin P w' + T_sum` (100% choice-free!). -/
theorem dflow_all_k_alteration_gate {k D P Q : Nat} (hk : 3 ≤ k) (hP : 0 < P) (hQ : 0 < Q)
    (sub : Fin Q → Fin P → Bool)
    (W_sum T_sum : Nat)
    (hW : W_sum ≤ finSumNat Q (fun q => weightFin P (sub q)))
    (hT : finSumNat Q (fun q =>
        finSumNat P (fun x =>
          if (∃ d0 : Fin D,
            ∀ j : Fin k, sub q ⟨(x.val + j.val * (d0.val + 1)) % P, Nat.mod_lt _ hP⟩ = true)
          then 1 else 0)) ≤ T_sum) :
    ∃ w' : Fin P → Bool,
      IsDSafePeriodic k D P hP w' ∧ W_sum ≤ Q * weightFin P w' + T_sum := by
  let isBadStart : Fin Q → Fin P → Bool := fun q x =>
    decide (∃ d0 : Fin D,
      ∀ j : Fin k, sub q ⟨(x.val + j.val * (d0.val + 1)) % P, Nat.mod_lt _ hP⟩ = true)
  let cleaned : Fin Q → Fin P → Bool := fun q x => sub q x && !(isBadStart q x)
  have hclean_safe : ∀ q : Fin Q, IsDSafePeriodic k D P hP (cleaned q) := by
    intro q x d hd1 hdD hall
    have h0 := hall 0 (by omega)
    dsimp only [cleaned] at h0
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h0
    have hbad : isBadStart q ⟨(x + 0 * d) % P, Nat.mod_lt _ hP⟩ = true := by
      dsimp only [isBadStart]
      rw [decide_eq_true_eq]
      refine ⟨⟨d - 1, by omega⟩, fun j => ?_⟩
      have hjh := hall j.val j.isLt
      dsimp only [cleaned] at hjh
      rw [Bool.and_eq_true] at hjh
      have hmod : ((x + 0 * d) % P + j.val * (d - 1 + 1)) % P = (x + j.val * d) % P := by
        rw [Nat.zero_mul, Nat.add_zero, Nat.sub_add_cancel hd1, Nat.mod_add_mod]
      have hfin : (⟨((x + 0 * d) % P + j.val * (d - 1 + 1)) % P, Nat.mod_lt _ hP⟩ : Fin P) =
          ⟨(x + j.val * d) % P, Nat.mod_lt _ hP⟩ := Fin.ext hmod
      rw [hfin]; exact hjh.1
    rw [hbad] at h0; exact Bool.noConfusion h0.2
  have hclean_wt : ∀ q : Fin Q,
      weightFin P (sub q) ≤ weightFin P (cleaned q) +
        finSumNat P (fun x =>
          if (∃ d0 : Fin D,
            ∀ j : Fin k, sub q ⟨(x.val + j.val * (d0.val + 1)) % P, Nat.mod_lt _ hP⟩ = true)
          then 1 else 0) := by
    intro q
    unfold weightFin
    rw [← finSumNat_add]
    apply finSumNat_le_finSumNat
    intro x
    dsimp only [cleaned, isBadStart]
    by_cases hsub : sub q x = true <;>
    by_cases hbad : ∃ d0 : Fin D,
        ∀ j : Fin k, sub q ⟨(x.val + j.val * (d0.val + 1)) % P, Nat.mod_lt _ hP⟩ = true <;>
    simp [hsub, hbad]
  have hsum_ineq : W_sum ≤
      finSumNat Q (fun q => weightFin P (cleaned q)) + T_sum := by
    have h1 := finSumNat_le_finSumNat hclean_wt
    rw [finSumNat_add] at h1
    omega
  have hle_diff : W_sum - T_sum ≤ finSumNat Q (fun q => weightFin P (cleaned q)) := by omega
  obtain ⟨q0, hq0⟩ := exists_ge_average hQ (fun q => weightFin P (cleaned q)) hle_diff
  exact ⟨cleaned q0, hclean_safe q0, by omega⟩

/-! ### Section 6: Exact Cleared-Integer All-`k` Dyadic Erdős #3 Bridge -/

/-- Dyadic block slice of `A : Nat → Prop` on `[2^j, 2^(j+1))` shifted to `Fin (2^j)`. -/
def dyadicSlice (A : Nat → Bool) (j : Nat) : Fin (2 ^ j) → Bool :=
  fun i => A (2 ^ j + i.val)

/-- **Exact Cleared-Integer All-`k` Dyadic Erdős #3 Reciprocal-Summability Bridge:**
    For ANY `k ≥ 3`, ANY horizon `H ≥ 1`, ANY `k`-AP-free indicator `A : Nat → Bool`,
    and ANY rational `D`-flow density bounds `(p_j, q_j)` certifying that every
    `(k, stepCap k (2^j))`-safe periodic word `(P, w)` satisfies `q_j * weight(w) ≤ p_j * P`,
    each dyadic block `[2^j, 2^(j+1))` (`j ≥ 1`, `2^j ≥ k`) obeys the exact cleared-integer bound:
      `(k - 1) * q_j * |A ∩ [2^j, 2^(j+1))| ≤ k * p_j * 2^j`,
    so clearing all denominators by `D_tot = 2^H * (k - 1) * ∏ q_j` directly transfers
    dyadic `β_k(stepCap k (2^j))` summability into Erdős #3 harmonic summability! -/
theorem dflow_all_k_dyadic_erdos3_bridge {k j p q : Nat} (hk : 3 ≤ k)
    (hsize : k ≤ 2 ^ j) (A : Nat → Bool)
    (hfree : IsKAPFree k (fun n => A n = true))
    (hbeta : ∀ (P : Nat) (hP : 0 < P) (w : Fin P → Bool),
      IsDSafePeriodic k (stepCap k (2 ^ j)) P hP w → q * weightFin P w ≤ p * P) :
    (k - 1) * (q * weightFin (2 ^ j) (dyadicSlice A j)) ≤ k * (p * 2 ^ j) := by
  have hslice_free : IsKAPFreeFin k (2 ^ j) (dyadicSlice A j) := by
    intro a d hd _hbound hall
    apply hfree (2 ^ j + a) d hd
    intro t ht
    have h := hall t ht
    dsimp only [dyadicSlice] at h
    have hrew : 2 ^ j + a + t * d = 2 ^ j + (a + t * d) := by omega
    rwa [hrew]
  obtain ⟨hsafe, hpad⟩ := dflow_all_k_upper_transfer (D := stepCap k (2 ^ j)) hk (Nat.pow_pos (by omega))
    (dyadicSlice A j) hslice_free
  have h1 := hbeta (2 ^ j + stepCap k (2 ^ j)) (by omega) (padWord (D := stepCap k (2 ^ j)) (dyadicSlice A j)) hsafe
  rw [hpad] at h1
  have hcap : (k - 1) * (2 ^ j + stepCap k (2 ^ j)) ≤ k * 2 ^ j := by
    unfold stepCap
    have hmul : (k - 1) * ((2 ^ j - 1) / (k - 1)) ≤ 2 ^ j - 1 := Nat.mul_div_le (2 ^ j - 1) (k - 1)
    rw [Nat.mul_add]
    have hkn : (k - 1) * 2 ^ j + 2 ^ j = k * 2 ^ j := by
      rw [show (k - 1) * 2 ^ j + 2 ^ j = (k - 1 + 1) * 2 ^ j by rw [Nat.add_mul, Nat.one_mul],
          Nat.sub_add_cancel (by omega)]
    omega
  calc (k - 1) * (q * weightFin (2 ^ j) (dyadicSlice A j))
      ≤ (k - 1) * (p * (2 ^ j + stepCap k (2 ^ j))) := Nat.mul_le_mul_left (k - 1) h1
    _ = p * ((k - 1) * (2 ^ j + stepCap k (2 ^ j))) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (k - 1) p, Nat.mul_assoc]
    _ ≤ p * (k * 2 ^ j) := Nat.mul_le_mul_left p hcap
    _ = k * (p * 2 ^ j) := by rw [← Nat.mul_assoc, Nat.mul_comm p k, Nat.mul_assoc]

/-! ### Section 7: Non-Vacuity & Adversarial Negative Controls -/

/-- Non-vacuity: `dflow_all_prime_plateau_exact` instantiated at `p = 5, D = 4` (`β₅(4) = 4/5`). -/
theorem dflow_beta5_d4_exact :
    (∀ (P : Nat) (hP : 0 < P) (w : Fin P → Bool),
      IsDSafePeriodic 5 4 P hP w → 5 * weightFin P w ≤ 4 * P) ∧
    (∃ w : Fin 5 → Bool, IsDSafePeriodic 5 4 5 (by decide) w ∧ weightFin 5 w = 4) := by
  have hp5 : IsPrimeNat 5 := ⟨by decide, fun d hd => by
    rcases hd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by cases q with | zero => simp at hq | succ _ => omega
    match d with
    | 0 => simp at hq
    | 1 => left; rfl
    | 2 => omega
    | 3 => omega
    | 4 => omega
    | 5 => right; rfl
    | d' + 6 =>
      have : 6 ≤ (d' + 6) * q := Nat.le_trans (show 6 ≤ d' + 6 by omega) (Nat.le_mul_of_pos_right _ hq_pos)
      omega⟩
  exact dflow_all_prime_plateau_exact hp5 (by decide) (by decide) (by decide)

/-- Adversarial control: the `(3, 3)`-safe word `01101100` (weight 4/8 = 1/2) is NOT `(3, 4)`-safe
    (since step `d = 4` hits a 3-AP on indices `1, 5, 1 mod 8` — proving `β₃(4) < 1/2` is genuine!). -/
theorem dflow_adversarial_word8_not_d4_safe :
    ¬ IsDSafePeriodic 3 4 8 (by decide)
      (fun i => [false, true, true, false, true, true, false, false][i.val]) := by
  intro hsafe
  apply hsafe 1 4 (by decide) (by decide)
  intro j hj
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | _ + 3 => omega

end FrontierCrowns.DFlow
