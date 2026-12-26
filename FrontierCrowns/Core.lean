-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
-- ORCID: 0009-0006-8168-9648

/-!
# Shared Zero-Mathlib Core (`FrontierCrowns.Core`)

Pure-Lean 4.36.0 foundational definitions and finite summation/arithmetic lemmas
shared across all five pillars:
- `IsKAPFree` (`k`-AP-free predicate on `Nat → Prop` and on finite `Bool` indicators)
- `finSumNat` / `finSumInt` (exact finite sums over `Fin n` with linearity, monotonicity,
  double-sum swapping, and averaging / pigeonhole principles)
- `IsPrimeNat`, `IsQR`, `IsQNR` (elementary modular arithmetic)
- `Log2UpperCert` (pure-integer powering brackets for `log₂(b / a) ≤ p / q`)

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, `autoImplicit = false`.
-/

namespace FrontierCrowns

/-! ### Section 1: Finite Sums over `Fin n` (Nat and Int) -/

/-- Exact recursive finite sum `∑_{i=0}^{n-1} f i` over `Nat`. -/
def finSumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSumNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Exact recursive finite sum `∑_{i=0}^{n-1} f i` over `Int`. -/
def finSumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSumNat n f = finSumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumNat]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSumNat_add {n : Nat} (f g : Fin n → Nat) :
    finSumNat n (fun i => f i + g i) = finSumNat n f + finSumNat n g := by
  induction n with
  | zero => simp [finSumNat]
  | succ n ih =>
    simp only [finSumNat]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSumNat_const (n c : Nat) :
    finSumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [finSumNat]
  | succ n ih =>
    simp only [finSumNat, ih, Nat.succ_mul]

theorem finSumNat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSumNat n (fun i => c * f i) = c * finSumNat n f := by
  induction n with
  | zero => simp [finSumNat]
  | succ n ih =>
    simp only [finSumNat, ih (fun i => f i.castSucc), Nat.mul_add]

theorem finSumNat_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    finSumNat n (fun i => f i * c) = finSumNat n f * c := by
  induction n with
  | zero => simp [finSumNat]
  | succ n ih =>
    simp only [finSumNat, ih (fun i => f i.castSucc), Nat.add_mul]

theorem finSumNat_le_finSumNat {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSumNat n f ≤ finSumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finSumNat]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem finSumNat_le_mul_max {n M : Nat} {f : Fin n → Nat} (h : ∀ i, f i ≤ M) :
    finSumNat n f ≤ n * M := by
  calc finSumNat n f ≤ finSumNat n (fun _ => M) := finSumNat_le_finSumNat h
    _ = n * M := finSumNat_const n M

theorem mul_min_le_finSumNat {n m : Nat} {f : Fin n → Nat} (h : ∀ i, m ≤ f i) :
    n * m ≤ finSumNat n f := by
  calc n * m = finSumNat n (fun _ => m) := (finSumNat_const n m).symm
    _ ≤ finSumNat n f := finSumNat_le_finSumNat h

/-- Exact discrete pigeonhole / averaging principle: if `n > 0` and `B ≤ finSumNat n f`,
    there exists `i : Fin n` with `B ≤ n * f i`. -/
theorem exists_ge_average {n B : Nat} (hn : 0 < n) (f : Fin n → Nat)
    (hsum : B ≤ finSumNat n f) :
    ∃ i : Fin n, B ≤ n * f i := by
  have hmax : ∀ k (g : Fin k → Nat), 0 < k → ∃ i : Fin k, ∀ j : Fin k, g j ≤ g i := by
    intro k
    induction k with
    | zero => intro _ hk; omega
    | succ k ih =>
      intro g _
      cases k with
      | zero =>
        refine ⟨⟨0, by omega⟩, fun j => ?_⟩
        have hj : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega)
        rw [hj]; exact Nat.le_refl _
      | succ k' =>
        obtain ⟨i0, hi0⟩ := ih (fun x => g x.castSucc) (by omega)
        let last : Fin (k' + 2) := ⟨k' + 1, by omega⟩
        by_cases hcmp : g i0.castSucc ≤ g last
        · refine ⟨last, fun j => ?_⟩
          by_cases hj : j.val = k' + 1
          · have : j = last := Fin.ext hj
            rw [this]; exact Nat.le_refl _
          · have hjlt : j.val < k' + 1 := by have := j.isLt; omega
            have h1 := hi0 ⟨j.val, hjlt⟩
            exact Nat.le_trans h1 hcmp
        · refine ⟨i0.castSucc, fun j => ?_⟩
          by_cases hj : j.val = k' + 1
          · have : j = last := Fin.ext hj
            rw [this]; omega
          · have hjlt : j.val < k' + 1 := by have := j.isLt; omega
            exact hi0 ⟨j.val, hjlt⟩
  obtain ⟨i, hi⟩ := hmax n f hn
  exact ⟨i, Nat.le_trans hsum (finSumNat_le_mul_max hi)⟩

/-- Exact dual pigeonhole / averaging principle: if `n > 0` and `finSumNat n f ≤ B`,
    there exists `i : Fin n` with `n * f i ≤ B`. -/
theorem exists_le_average {n B : Nat} (hn : 0 < n) (f : Fin n → Nat)
    (hsum : finSumNat n f ≤ B) :
    ∃ i : Fin n, n * f i ≤ B := by
  have hmin : ∀ k (g : Fin k → Nat), 0 < k → ∃ i : Fin k, ∀ j : Fin k, g i ≤ g j := by
    intro k
    induction k with
    | zero => intro _ hk; omega
    | succ k ih =>
      intro g _
      cases k with
      | zero =>
        refine ⟨⟨0, by omega⟩, fun j => ?_⟩
        have hj : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega)
        rw [hj]; exact Nat.le_refl _
      | succ k' =>
        obtain ⟨i0, hi0⟩ := ih (fun x => g x.castSucc) (by omega)
        let last : Fin (k' + 2) := ⟨k' + 1, by omega⟩
        by_cases hcmp : g last ≤ g i0.castSucc
        · refine ⟨last, fun j => ?_⟩
          by_cases hj : j.val = k' + 1
          · have : j = last := Fin.ext hj
            rw [this]; exact Nat.le_refl _
          · have hjlt : j.val < k' + 1 := by have := j.isLt; omega
            exact Nat.le_trans hcmp (hi0 ⟨j.val, hjlt⟩)
        · refine ⟨i0.castSucc, fun j => ?_⟩
          by_cases hj : j.val = k' + 1
          · have : j = last := Fin.ext hj
            rw [this]; omega
          · have hjlt : j.val < k' + 1 := by have := j.isLt; omega
            exact hi0 ⟨j.val, hjlt⟩
  obtain ⟨i, hi⟩ := hmin n f hn
  exact ⟨i, Nat.le_trans (mul_min_le_finSumNat hi) hsum⟩

/-- Exact Fubini double-sum swap over `Fin m × Fin n`. -/
theorem finSumNat_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    finSumNat m (fun i => finSumNat n (fun j => f i j)) =
    finSumNat n (fun j => finSumNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSumNat]
    symm
    have h0 : finSumNat n (fun _ => 0) = n * 0 := finSumNat_const n 0
    simpa [Nat.mul_zero] using h0
  | succ m ih =>
    simp only [finSumNat]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSumNat_add]

/-- Bijection invariance for `finSumNat`: if `σ : Fin n → Fin n` has a two-sided inverse `τ`,
    then `∑ f (σ i) = ∑ f i`. -/
theorem finSumNat_single {n : Nat} (k : Fin n) (v : Nat) :
    finSumNat n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSumNat]
    by_cases hk : k.val = n
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hkeq
      have hzero : finSumNat n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then v else 0) = 0 := by
        have hcongr : finSumNat n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then v else 0) =
            finSumNat n (fun _ => 0) := by
          apply finSumNat_congr
          intro i
          have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro h; have := congrArg Fin.val h; dsimp [Fin.castSucc] at this; have := i.isLt; omega
          simp [hne]
        rw [hcongr, finSumNat_const, Nat.mul_zero]
      rw [hzero, Nat.zero_add]; simp
    · have hklt : k.val < n := by have := k.isLt; omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro h; have := congrArg Fin.val h; exact hk this.symm
      rw [ite_eq_right (by intro h; exact absurd h hne_last), Nat.add_zero]
      have hcongr : finSumNat n (fun i : Fin n => if i.castSucc = k then v else 0) =
          finSumNat n (fun i : Fin n => if i = k' then v else 0) := by
        apply finSumNat_congr
        intro i
        have hiff : (i.castSucc = k) ↔ (i = k') := by
          constructor
          · intro h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
          · intro h; exact Fin.ext (by have := congrArg Fin.val h; simpa [k'] using this)
        simp only [hiff]
      rw [hcongr, ih k']

theorem finSumNat_bijective {n : Nat} (σ τ : Fin n → Fin n)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) (f : Fin n → Nat) :
    finSumNat n (fun i => f (σ i)) = finSumNat n f := by
  have hL : finSumNat n (fun i => f (σ i)) =
      finSumNat n (fun i => finSumNat n (fun j => if σ i = j then f j else 0)) := by
    apply finSumNat_congr; intro i
    have hcongr : finSumNat n (fun j => if σ i = j then f j else 0) =
        finSumNat n (fun j => if j = σ i then f (σ i) else 0) := by
      apply finSumNat_congr; intro j
      by_cases h : j = σ i
      · subst h; simp
      · have h' : σ i ≠ j := Ne.symm h
        simp [h, h']
    rw [hcongr, finSumNat_single]
  have hR : finSumNat n f =
      finSumNat n (fun j => finSumNat n (fun i => if σ i = j then f j else 0)) := by
    apply finSumNat_congr; intro j
    have hcongr : finSumNat n (fun i => if σ i = j then f j else 0) =
        finSumNat n (fun i => if i = τ j then f j else 0) := by
      apply finSumNat_congr; intro i
      have hiff : σ i = j ↔ i = τ j := by
        constructor
        · intro h; rw [← h, hτσ]
        · intro h; rw [h, hστ]
      simp only [hiff]
    rw [hcongr, finSumNat_single]
  rw [hL, finSumNat_comm, ← hR]

/-- Exact cyclic shift invariance of `finSumNat` over `Fin n`. -/
theorem finSumNat_cyclic_shift {n : Nat} (hn : 0 < n) (shift : Nat) (f : Fin n → Nat) :
    finSumNat n (fun i => f ⟨(i.val + shift) % n, Nat.mod_lt _ hn⟩) = finSumNat n f := by
  let s := shift % n
  let invs := (n - s) % n
  let σ : Fin n → Fin n := fun i => ⟨(i.val + shift) % n, Nat.mod_lt _ hn⟩
  let τ : Fin n → Fin n := fun i => ⟨(i.val + invs) % n, Nat.mod_lt _ hn⟩
  have hlt : s < n := Nat.mod_lt shift hn
  have hs_invs : (invs + shift) % n = 0 := by
    dsimp only [invs]
    have hsum : n - s + shift = n * (shift / n + 1) := by
      have hdm := Nat.div_add_mod shift n
      dsimp only [s] at hlt ⊢
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [Nat.mod_add_mod, hsum, Nat.mul_mod_right]
  apply finSumNat_bijective σ τ
  · intro i
    apply Fin.ext
    dsimp only [σ, τ]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, hs_invs, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
  · intro i
    apply Fin.ext
    dsimp only [σ, τ]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm shift invs,
        Nat.add_mod, hs_invs, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]

/-! ### Section 2: `finSumInt` Linear Algebra & Telescoping -/

theorem finSumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSumInt n f = finSumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSumInt_add {n : Nat} (f g : Fin n → Int) :
    finSumInt n (fun i => f i + g i) = finSumInt n f + finSumInt n g := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSumInt_sub {n : Nat} (f g : Fin n → Int) :
    finSumInt n (fun i => f i - g i) = finSumInt n f - finSumInt n g := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSumInt_const (n : Nat) (c : Int) :
    finSumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt, ih]
    have : ((n + 1 : Nat) : Int) * c = (n : Int) * c + c := by
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    omega

theorem finSumInt_le_finSumInt {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSumInt n f ≤ finSumInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [finSumInt]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

/-- Exact cyclic telescoping identity over `Int`: `∑_{i=0}^{P-1} (φ(i) - φ((i+1) mod P)) = 0`. -/
theorem finSumInt_cyclic_telescope {P : Nat} (hP : 0 < P) (φ : Fin P → Int) :
    finSumInt P (fun i => φ i - φ ⟨(i.val + 1) % P, Nat.mod_lt _ hP⟩) = 0 := by
  have hlin : ∀ m (hm : m ≤ P),
      finSumInt m (fun i => φ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ -
        φ ⟨(i.val + 1) % P, Nat.mod_lt _ hP⟩) =
      if m = 0 then 0 else φ ⟨0, hP⟩ - φ ⟨m % P, Nat.mod_lt _ hP⟩ := by
    intro m
    induction m with
    | zero => intro _; simp [finSumInt]
    | succ m ih =>
      intro hmp
      simp only [finSumInt, Fin.val_castSucc]
      rw [ih (by omega)]
      cases m with
      | zero =>
        simp only [↓reduceIte, Int.zero_add]
        rfl
      | succ m' =>
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
        have hlt : m' + 1 < P := by omega
        have hmod : (m' + 1) % P = m' + 1 := Nat.mod_eq_of_lt hlt
        have heq : (⟨(m' + 1) % P, Nat.mod_lt _ hP⟩ : Fin P) = ⟨m' + 1, hlt⟩ := Fin.ext hmod
        rw [heq]
        omega
  have hfull := hlin P (Nat.le_refl P)
  have hne : P ≠ 0 := by omega
  simp only [hne, ↓reduceIte] at hfull
  have hmod0 : (⟨P % P, Nat.mod_lt _ hP⟩ : Fin P) = ⟨0, hP⟩ := Fin.ext (Nat.mod_self P)
  rw [hmod0, Int.sub_self] at hfull
  exact hfull

theorem finSumInt_of_finSumNat {n : Nat} (f : Fin n → Nat) :
    finSumInt n (fun i => (f i : Int)) = (finSumNat n f : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt, finSumNat, ih (fun i => f i.castSucc), Int.natCast_add]

/-! ### Section 3: Core Arithmetic Progression & Primality Predicates -/

/-- A subset `A : Nat → Prop` is `k`-AP-free: no `a` and `d ≥ 1` have `a + j * d ∈ A` for all `j < k`. -/
def IsKAPFree (k : Nat) (A : Nat → Prop) : Prop :=
  ∀ a d : Nat, 0 < d → ¬ (∀ j < k, A (a + j * d))

/-- A finite boolean subset `S : Fin N → Bool` is `k`-AP-free inside `[0, N)`. -/
def IsKAPFreeFin (k N : Nat) (S : Fin N → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → (hbound : a + (k - 1) * d < N) →
    ¬ (∀ j : Nat, (hj : j < k) → S ⟨a + j * d, by
      have h1 : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      have h2 : a + j * d ≤ a + (k - 1) * d := Nat.add_le_add_left h1 a
      exact Nat.lt_of_le_of_lt h2 hbound⟩ = true)

/-- Weight (cardinality) of a finite boolean subset `S : Fin N → Bool`. -/
def weightFin (N : Nat) (S : Fin N → Bool) : Nat :=
  finSumNat N (fun i => if S i then 1 else 0)

/-- Extremal `k`-AP-free number `r_k(N)` characterized cleanly via existence + maximality. -/
def IsExtremalKAP (k N r : Nat) : Prop :=
  (∃ S : Fin N → Bool, IsKAPFreeFin k N S ∧ weightFin N S = r) ∧
  (∀ S : Fin N → Bool, IsKAPFreeFin k N S → weightFin N S ≤ r)

/-- Elementary primality predicate (zero Mathlib). -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Quadratic residue modulo `p`. -/
def IsQR (p r : Nat) : Prop :=
  r % p ≠ 0 ∧ ∃ x : Nat, x < p ∧ (x * x) % p = r % p

/-- Exact pure-integer certificate for `log₂(b / a) ≤ p / q`: `0 < a ∧ 0 < q ∧ b^q ≤ 2^p · a^q`. -/
def Log2UpperCert (a b p q : Nat) : Prop :=
  0 < a ∧ 0 < q ∧ b ^ q ≤ 2 ^ p * a ^ q

theorem log2UpperCert_of_shift {a b p q : Nat} (ha : 0 < a) (hq : 0 < q)
    (h : b ^ q ≤ (1 <<< p) * a ^ q) : Log2UpperCert a b p q :=
  ⟨ha, hq, by rwa [Nat.shiftLeft_eq, Nat.one_mul] at h⟩

end FrontierCrowns
