/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 4A (`EllenbergGijswijtSliceRank.lean`):
100% Self-Contained, Zero-Mathlib, End-to-End Lean 4.36.0 Formalization of:
1. Finite-field linear algebra over `𝔽₃ = Fin 3` (`f3_rank_nullity`, `f3_max_support_kernel`);
2. Tao's Diagonal Slice-Rank Lower Bound over `𝔽₃` (`f3_diagonal_slice_rank_ge`);
3. Exact Ellenberg–Gijswijt / Tao Polynomial Slice-Rank Decomposition
   `∏_{i<n} (1 - (x_i + y_i + z_i)²) = ∑ r₁ + ∑ r₂ + ∑ r₃` with `r₁ = r₂ = r₃ = M(n, ⌊2n/3⌋)`;
4. Exact Pure-`Nat` Chernoff Upper Bound `M(n, ⌊2n/3⌋)³ (p² q⁴)^n ≤ (q² + p q + p²)^{3n}`;
5. **Tricolored Sum-Free Theorem (`tricolored_sumfree_eg_275510462`)** AND
   **Cap-Set Upper Bound (`capset_f3_eg_275510462`)**:
     `∀ n ≥ 0, |A| · 100000000^n ≤ 3 · 275510462^n`   (`r₃(𝔽₃ⁿ) ≤ 3 · (2.75510462)^n`),
   strictly sharpening both Tao `4a.md` (`2.756`) and `2.755105` via `p/q = 59307/100000`!

Honest verification boundary: Exact asymptotic cap-set base `C_{4a} = lim r₃(𝔽₃ⁿ)^{1/n}`
remains OPEN (`2.2202 ≤ C_{4a} ≤ 2.75510462...`). Ellenberg–Gijswijt (2017) and Tao (2016)
slice-rank methodology are explicitly credited.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

namespace FrontierCrowns.EllenbergGijswijt

/-! ### Part 1: Elementary Field Laws for `𝔽₃ = Fin 3` -/

private theorem f3_add_comm (a b : Fin 3) : a + b = b + a := by revert a b; decide
private theorem f3_add_assoc (a b c : Fin 3) : a + b + c = a + (b + c) := by revert a b c; decide
private theorem f3_add_zero (a : Fin 3) : a + 0 = a := by revert a; decide
private theorem f3_zero_add (a : Fin 3) : 0 + a = a := by revert a; decide
private theorem f3_add_neg_self (a : Fin 3) : a + (-a) = 0 := by revert a; decide
private theorem f3_sub_eq_add_neg (a b : Fin 3) : a - b = a + (-b) := by revert a b; decide
private theorem f3_mul_comm (a b : Fin 3) : a * b = b * a := by revert a b; decide
private theorem f3_mul_assoc (a b c : Fin 3) : a * b * c = a * (b * c) := by revert a b c; decide
private theorem f3_mul_one (a : Fin 3) : a * 1 = a := by revert a; decide
private theorem f3_one_mul (a : Fin 3) : 1 * a = a := by revert a; decide
private theorem f3_mul_zero (a : Fin 3) : a * 0 = 0 := by revert a; decide
private theorem f3_zero_mul (a : Fin 3) : 0 * a = 0 := by revert a; decide
private theorem f3_mul_add (a b c : Fin 3) : a * (b + c) = a * b + a * c := by revert a b c; decide
private theorem f3_add_mul (a b c : Fin 3) : (a + b) * c = a * c + b * c := by revert a b c; decide
private theorem f3_mul_neg (a b : Fin 3) : a * (-b) = -(a * b) := by revert a b; decide
private theorem f3_neg_mul (a b : Fin 3) : (-a) * b = -(a * b) := by revert a b; decide
private theorem f3_mul_sub (a b c : Fin 3) : a * (b - c) = a * b - a * c := by revert a b c; decide
private theorem f3_sub_mul (a b c : Fin 3) : (a - b) * c = a * c - b * c := by revert a b c; decide
private theorem f3_inv_mul {a : Fin 3} (ha : a ≠ 0) : a * a = 1 := by revert a ha; decide
private theorem f3_mul_ne_zero {a b : Fin 3} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by revert a b ha hb; decide
private theorem f3_indicator (t : Fin 3) : (1 : Fin 3) - t * t = if t = 0 then 1 else 0 := by revert t; decide
private theorem f3_add_add_zero_iff (a b c : Fin 3) : a + b + c = 0 ↔ a + c = b + b := by revert a b c; decide

/-! ### Part 2: Finite Sums & Products over `Fin n` in `𝔽₃` -/

def finSum3 : ∀ {n : Nat}, (Fin n → Fin 3) → Fin 3
  | 0, _ => 0
  | _ + 1, f => finSum3 (fun i => f i.castSucc) + f (Fin.last _)

def finProd3 : ∀ {n : Nat}, (Fin n → Fin 3) → Fin 3
  | 0, _ => 1
  | _ + 1, f => finProd3 (fun i => f i.castSucc) * f (Fin.last _)

private theorem finSum3_congr {n : Nat} {f g : Fin n → Fin 3} (h : ∀ i, f i = g i) :
    finSum3 f = finSum3 g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum3]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem finSum3_zero (n : Nat) : finSum3 (fun _ : Fin n => (0 : Fin 3)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum3, ih, f3_zero_add]

private theorem finSum3_add {n : Nat} (f g : Fin n → Fin 3) :
    finSum3 (fun i => f i + g i) = finSum3 f + finSum3 g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum3]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    generalize finSum3 (fun i => f i.castSucc) = a
    generalize finSum3 (fun i => g i.castSucc) = b
    generalize f (Fin.last n) = c
    generalize g (Fin.last n) = d
    revert a b c d; decide

private theorem finSum3_sub {n : Nat} (f g : Fin n → Fin 3) :
    finSum3 (fun i => f i - g i) = finSum3 f - finSum3 g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum3]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    generalize finSum3 (fun i => f i.castSucc) = a
    generalize finSum3 (fun i => g i.castSucc) = b
    generalize f (Fin.last n) = c
    generalize g (Fin.last n) = d
    revert a b c d; decide

private theorem finSum3_mul_left {n : Nat} (c : Fin 3) (f : Fin n → Fin 3) :
    finSum3 (fun i => c * f i) = c * finSum3 f := by
  induction n with
  | zero => exact (f3_mul_zero c).symm
  | succ n ih =>
    simp only [finSum3, f3_mul_add]
    rw [ih (fun i => f i.castSucc)]

private theorem finSum3_mul_right {n : Nat} (f : Fin n → Fin 3) (c : Fin 3) :
    finSum3 (fun i => f i * c) = finSum3 f * c := by
  induction n with
  | zero => exact (f3_zero_mul c).symm
  | succ n ih =>
    simp only [finSum3, f3_add_mul]
    rw [ih (fun i => f i.castSucc)]

private theorem finSum3_swap {m n : Nat} (f : Fin m → Fin n → Fin 3) :
    finSum3 (fun i => finSum3 (fun j => f i j)) = finSum3 (fun j => finSum3 (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum3]
    exact (finSum3_zero n).symm
  | succ m ih =>
    simp only [finSum3]
    rw [ih (fun i j => f i.castSucc j), ← finSum3_add]

private theorem finSum3_single {n : Nat} (k : Fin n) (c : Fin 3) :
    finSum3 (fun i : Fin n => if i = k then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum3]
    by_cases hk : k = Fin.last n
    · subst hk
      have h0 : finSum3 (fun i : Fin n => if i.castSucc = Fin.last n then c else 0) = 0 := by
        rw [finSum3_congr (g := fun _ => 0) (fun i => by
          have hne : i.castSucc ≠ Fin.last n := fun h => by
            have := congrArg Fin.val h; dsimp [Fin.castSucc, Fin.last] at this; omega
          simp only [hne, ↓reduceIte])]
        exact finSum3_zero n
      rw [h0, f3_zero_add]; simp only [↓reduceIte]
    · have hklt : k.val < n := by
        have := k.isLt
        have hne : k.val ≠ n := fun h => hk (Fin.ext h)
        omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hcast : ∀ i : Fin n, (i.castSucc = k) ↔ (i = k') := fun i => by
        constructor
        · intro h; apply Fin.ext; exact @congrArg (Fin (n + 1)) Nat _ _ Fin.val h
        · intro h; apply Fin.ext; exact @congrArg (Fin n) Nat _ _ Fin.val h
      rw [finSum3_congr (g := fun i : Fin n => if i = k' then c else 0) (fun i => by
            by_cases hi : i = k'
            · subst hi
              have h1 : k'.castSucc = k := (hcast k').mpr rfl
              simp only [h1, ↓reduceIte]
            · have h2 : i.castSucc ≠ k := fun h => hi ((hcast i).mp h)
              simp only [hi, h2, ↓reduceIte]),
          ih k']
      have hne' : Fin.last n ≠ k := fun h => hk h.symm
      simp only [hne', ↓reduceIte, f3_add_zero]

/-- Skip-pivot embedding `Fin n → Fin (n + 1)` omitting `p`. -/
private def skipIdx {n : Nat} (p : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if h : j.val < p.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

private theorem skipIdx_ne {n : Nat} (p : Fin (n + 1)) (j : Fin n) : skipIdx p j ≠ p := by
  unfold skipIdx
  split
  · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro h; have := congrArg Fin.val h; dsimp at this; omega

private theorem skipIdx_inj {n : Nat} (p : Fin (n + 1)) {j₁ j₂ : Fin n}
    (h : skipIdx p j₁ = skipIdx p j₂) : j₁ = j₂ := by
  unfold skipIdx at h
  split at h <;> split at h <;>
  · have := congrArg Fin.val h; dsimp at this; apply Fin.ext; omega

private theorem finSum3_split_pivot {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → Fin 3) :
    finSum3 f = f p + finSum3 (fun j : Fin n => f (skipIdx p j)) := by
  induction n with
  | zero =>
    have hp0 : p = Fin.last 0 := Fin.ext (by omega)
    subst hp0
    simp only [finSum3, f3_zero_add, f3_add_zero]
  | succ n ih =>
    by_cases hp : p = Fin.last (n + 1)
    · subst hp
      change finSum3 (fun i : Fin (n + 1) => f i.castSucc) + f (Fin.last (n + 1)) =
             f (Fin.last (n + 1)) + finSum3 (fun j : Fin (n + 1) => f (skipIdx (Fin.last (n + 1)) j))
      rw [f3_add_comm]
      congr 1
      apply finSum3_congr; intro j
      congr 1; apply Fin.ext; unfold skipIdx
      have hlt : j.val < (Fin.last (n + 1)).val := j.isLt
      simp only [hlt, ↓reduceDIte]; rfl
    · have hplt : p.val < n + 1 := by
        have := p.isLt; have hne : p.val ≠ n + 1 := fun h => hp (Fin.ext h); omega
      let p' : Fin (n + 1) := ⟨p.val, hplt⟩
      have hp_eq : p'.castSucc = p := Fin.ext rfl
      have hskip_last : skipIdx p (Fin.last n) = Fin.last (n + 1) := by
        apply Fin.ext; unfold skipIdx
        have hnot : ¬ (Fin.last n).val < p.val := by dsimp [Fin.last]; omega
        simp only [hnot, ↓reduceDIte]; rfl
      have hskip_cast : ∀ j : Fin n, skipIdx p j.castSucc = (skipIdx p' j).castSucc := by
        intro j; apply Fin.ext; unfold skipIdx
        by_cases hlt : j.val < p.val
        · have h1 : j.castSucc.val < p.val := hlt
          have h2 : j.val < p'.val := hlt
          simp only [h1, h2, ↓reduceDIte]; rfl
        · have h1 : ¬ j.castSucc.val < p.val := hlt
          have h2 : ¬ j.val < p'.val := hlt
          simp only [h1, h2, ↓reduceDIte]; rfl
      change finSum3 (fun i => f i.castSucc) + f (Fin.last (n + 1)) =
             f p + (finSum3 (fun j => f (skipIdx p j.castSucc)) + f (skipIdx p (Fin.last n)))
      rw [ih p' (fun i => f i.castSucc), hp_eq, hskip_last,
          finSum3_congr (fun j => congrArg f (hskip_cast j)), f3_add_assoc]

/-- Splitting `Fin (a + b)` sum into left `Fin a` and right `Fin b`. -/
private theorem finSum3_append {a b : Nat} (f : Fin (a + b) → Fin 3) :
    finSum3 f =
      finSum3 (fun i : Fin a => f ⟨i.val, by omega⟩) +
      finSum3 (fun j : Fin b => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    simp only [finSum3, f3_add_zero]
    apply finSum3_congr; intro i; rfl
  | succ b ih =>
    change finSum3 (fun k : Fin (a + b) => f k.castSucc) + f (Fin.last (a + b)) =
           finSum3 (fun i : Fin a => f ⟨i.val, by omega⟩) +
           (finSum3 (fun j : Fin b => f ⟨a + j.val, by omega⟩) + f ⟨a + b, by omega⟩)
    rw [ih (fun k => f k.castSucc), f3_add_assoc]
    rfl

private theorem finProd3_indicator {n : Nat} (u : Fin n → Fin 3) :
    finProd3 (fun i => (1 : Fin 3) - u i * u i) = if (∀ i, u i = 0) then 1 else 0 := by
  induction n with
  | zero =>
    simp only [finProd3]
    split
    · rfl
    · next h => exact absurd (fun i => Fin.elim0 i) h
  | succ n ih =>
    simp only [finProd3]
    rw [ih (fun i => u i.castSucc), f3_indicator (u (Fin.last n))]
    by_cases h1 : ∀ i : Fin n, u i.castSucc = 0
    · by_cases h2 : u (Fin.last n) = 0
      · have hall : ∀ i : Fin (n + 1), u i = 0 := fun i => by
          by_cases hi : i.val < n
          · exact h1 ⟨i.val, hi⟩
          · have heq : i = Fin.last n := Fin.ext (by have := i.isLt; dsimp [Fin.last]; omega)
            rw [heq]; exact h2
        rw [show (if ∀ i : Fin n, u i.castSucc = 0 then (1 : Fin 3) else 0) = 1 from by split <;> first | rfl | exact absurd h1 ‹_›]
        rw [show (if u (Fin.last n) = 0 then (1 : Fin 3) else 0) = 1 from by split <;> first | rfl | exact absurd h2 ‹_›]
        rw [show (if ∀ i : Fin (n + 1), u i = 0 then (1 : Fin 3) else 0) = 1 from by split <;> first | rfl | exact absurd hall ‹_›]
        exact f3_one_mul 1
      · have hnot : ¬ (∀ i : Fin (n + 1), u i = 0) := fun h => h2 (h (Fin.last n))
        rw [show (if u (Fin.last n) = 0 then (1 : Fin 3) else 0) = 0 from by split <;> first | rfl | exact absurd ‹_› h2]
        rw [show (if ∀ i : Fin (n + 1), u i = 0 then (1 : Fin 3) else 0) = 0 from by split <;> first | rfl | exact absurd ‹_› hnot]
        exact f3_mul_zero _
    · have hnot : ¬ (∀ i : Fin (n + 1), u i = 0) := fun h => h1 (fun i => h i.castSucc)
      rw [show (if ∀ i : Fin n, u i.castSucc = 0 then (1 : Fin 3) else 0) = 0 from by split <;> first | rfl | exact absurd ‹_› h1]
      rw [show (if ∀ i : Fin (n + 1), u i = 0 then (1 : Fin 3) else 0) = 0 from by split <;> first | rfl | exact absurd ‹_› hnot]
      exact f3_zero_mul _

/-! ### Part 3: Zero-Mathlib `𝔽₃` Rank-Nullity & Tao's Diagonal Slice-Rank Theorem -/

/-- **ZERO-MATHLIB `𝔽₃` RANK-NULLITY THEOREM (`f3_rank_nullity`):**
    Any `R × C` homogeneous linear system over `𝔽₃` with strictly more columns than rows (`R < C`)
    has a nonzero kernel vector `v : Fin C → Fin 3`! -/
theorem f3_rank_nullity : ∀ (R C : Nat) (_hRC : R < C) (M : Fin R → Fin C → Fin 3),
    ∃ v : Fin C → Fin 3, (∃ j : Fin C, v j ≠ 0) ∧ (∀ i : Fin R, finSum3 (fun j => M i j * v j) = 0)
  | 0, C, hRC, _ =>
      ⟨fun j => if j.val = 0 then 1 else 0,
       ⟨⟨0, hRC⟩, by simp⟩,
       fun i => Fin.elim0 i⟩
  | R + 1, 0, hRC, _ => absurd hRC (by omega)
  | R + 1, C + 1, hRC, M => by
      by_cases hrow0 : ∀ j : Fin (C + 1), M 0 j = 0
      · -- Row 0 is identically zero; apply IH to the remaining R rows over C + 1 columns!
        obtain ⟨v, hv_ne, hv_ker⟩ := f3_rank_nullity R (C + 1) (by omega) (fun i j => M i.succ j)
        refine ⟨v, hv_ne, fun i => ?_⟩
        cases i using Fin.cases with
        | zero =>
          rw [finSum3_congr (g := fun _ => 0) (fun j => by rw [hrow0 j, f3_zero_mul])]
          exact finSum3_zero (C + 1)
        | succ i' => exact hv_ker i'
      · -- Pick a pivot column p with M 0 p ≠ 0 and eliminate column p!
        have hex : ∃ p : Fin (C + 1), M 0 p ≠ 0 := by
          by_cases h : ∃ p : Fin (C + 1), M 0 p ≠ 0
          · exact h
          · exfalso; apply hrow0; intro j
            by_cases hj : M 0 j = 0
            · exact hj
            · exact absurd ⟨j, hj⟩ h
        obtain ⟨p, hp⟩ := hex
        -- In 𝔽₃, inverse of a nonzero scalar a is a itself (a * a = 1)!
        let piv : Fin 3 := M 0 p
        have hpiv : piv * piv = 1 := f3_inv_mul hp
        let M' : Fin R → Fin C → Fin 3 := fun i j =>
          M i.succ (skipIdx p j) - (M i.succ p * piv) * M 0 (skipIdx p j)
        obtain ⟨w, ⟨j0, hj0⟩, hw_ker⟩ := f3_rank_nullity R C (by omega) M'
        let S0 : Fin 3 := finSum3 (fun j : Fin C => M 0 (skipIdx p j) * w j)
        let vp : Fin 3 := -(piv * S0)
        -- Extend w to Fin (C + 1) with v p = vp and v (skipIdx p j) = w j
        let v : Fin (C + 1) → Fin 3 := fun k =>
          if hlt : k.val < p.val then w ⟨k.val, by omega⟩
          else if heq : k.val = p.val then vp
          else w ⟨k.val - 1, by omega⟩
        have hv_p : v p = vp := by
          dsimp only [v]
          have h1 : ¬ p.val < p.val := by omega
          simp only [h1, ↓reduceDIte]
        have hv_skip : ∀ j : Fin C, v (skipIdx p j) = w j := by
          intro j; dsimp only [v, skipIdx]
          by_cases hlt : j.val < p.val
          · simp only [hlt, ↓reduceDIte]
          · have h1 : ¬ j.val + 1 < p.val := by omega
            have h2 : ¬ j.val + 1 = p.val := by omega
            simp only [hlt, h1, h2, ↓reduceDIte]
            congr 1
        refine ⟨v, ⟨skipIdx p j0, by rwa [hv_skip j0]⟩, fun i => ?_⟩
        rw [finSum3_split_pivot p (fun k => M i k * v k)]
        rw [hv_p, finSum3_congr (fun j => by rw [hv_skip j])]
        cases i using Fin.cases with
        | zero =>
          change piv * (-(piv * S0)) + S0 = 0
          rw [f3_mul_neg, ← f3_mul_assoc, hpiv, f3_one_mul, f3_add_comm, f3_add_neg_self]
        | succ i' =>
          have hrow := hw_ker i'
          dsimp only [M'] at hrow
          rw [finSum3_congr (fun j => f3_sub_mul ..), finSum3_sub] at hrow
          have hsub_eq : finSum3 (fun j : Fin C => M i'.succ p * piv * M 0 (skipIdx p j) * w j) =
              M i'.succ p * (piv * S0) := by
            dsimp only [S0]
            rw [← finSum3_mul_left, ← finSum3_mul_left]
            apply finSum3_congr; intro j; rw [f3_mul_assoc, f3_mul_assoc]
          rw [hsub_eq] at hrow
          have hneg : M i'.succ p * vp = -(M i'.succ p * (piv * S0)) := by
            dsimp only [vp]; exact f3_mul_neg ..
          rw [hneg, f3_add_comm, ← f3_sub_eq_add_neg]
          exact hrow

/-- Support count `|{j : Fin m | v j ≠ 0}|`. -/
private def suppCount : ∀ {m : Nat}, (Fin m → Fin 3) → Nat
  | 0, _ => 0
  | _ + 1, v => suppCount (fun i => v i.castSucc) + if v (Fin.last _) = 0 then 0 else 1

private theorem suppCount_le {m : Nat} (v : Fin m → Fin 3) : suppCount v ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [suppCount]; have := ih (fun i => v i.castSucc); split <;> omega

private theorem suppCount_add_disjoint {m : Nat} (v w : Fin m → Fin 3)
    (hdisj : ∀ j : Fin m, v j ≠ 0 → w j = 0) :
    suppCount (fun j => v j + w j) = suppCount v + suppCount w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [suppCount]
    rw [ih (fun i => v i.castSucc) (fun i => w i.castSucc) (fun i hi => hdisj i.castSucc hi)]
    by_cases hv : v (Fin.last m) = 0
    · simp only [hv, f3_zero_add, ↓reduceIte]; omega
    · have hw : w (Fin.last m) = 0 := hdisj (Fin.last m) hv
      simp only [hv, hw, f3_add_zero, ↓reduceIte]; omega

private theorem suppCount_pos_of_ne_zero {m : Nat} {w : Fin m → Fin 3}
    (hex : ∃ j : Fin m, w j ≠ 0) : 0 < suppCount w := by
  induction m with
  | zero => obtain ⟨j, _⟩ := hex; exact Fin.elim0 j
  | succ m ih =>
    obtain ⟨j, hj⟩ := hex
    simp only [suppCount]
    by_cases hlast : j = Fin.last m
    · subst hlast; simp only [hj, ↓reduceIte]; omega
    · have hlt : j.val < m := by have := j.isLt; have : j.val ≠ m := fun h => hlast (Fin.ext h); omega
      have hpos := ih (w := fun i => w i.castSucc) ⟨⟨j.val, hlt⟩, hj⟩
      omega

/-- Exact list of indices where a predicate `P : Fin m → Bool` holds (`Nodup`, exact length). -/
private def idxListOfPred : ∀ {m : Nat}, (Fin m → Bool) → List (Fin m)
  | 0, _ => []
  | _ + 1, P =>
      let prev := (idxListOfPred (fun i => P i.castSucc)).map Fin.castSucc
      if P (Fin.last _) then prev ++ [Fin.last _] else prev

private theorem idxListOfPred_mem {m : Nat} (P : Fin m → Bool) (j : Fin m) :
    j ∈ idxListOfPred P ↔ P j = true := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    simp only [idxListOfPred]
    by_cases hlast : j = Fin.last m
    · subst hlast
      cases hp : P (Fin.last m)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map]
        constructor
        · rintro ⟨i, _, hi⟩; have := congrArg Fin.val hi; dsimp [Fin.castSucc, Fin.last] at this; omega
        · intro h; exact False.elim h
      · simp only [↓reduceIte, List.mem_append, List.mem_singleton, or_true]
    · have hlt : j.val < m := by have := j.isLt; have : j.val ≠ m := fun h => hlast (Fin.ext h); omega
      let j' : Fin m := ⟨j.val, hlt⟩
      have hcast : j'.castSucc = j := Fin.ext rfl
      cases hp : P (Fin.last m) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append,
          List.mem_singleton, hlast, or_false, List.mem_map]
      · constructor
        · rintro ⟨i, hi, heq⟩; rw [← heq]; exact (ih (fun t => P t.castSucc) i).mp hi
        · intro hP; exact ⟨j', (ih (fun t => P t.castSucc) j').mpr (by rwa [hcast]), hcast⟩
      · constructor
        · rintro ⟨i, hi, heq⟩; rw [← heq]; exact (ih (fun t => P t.castSucc) i).mp hi
        · intro hP; exact ⟨j', (ih (fun t => P t.castSucc) j').mpr (by rwa [hcast]), hcast⟩

private theorem idxListOfPred_nodup {m : Nat} (P : Fin m → Bool) : (idxListOfPred P).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ m ih =>
    simp only [idxListOfPred]
    have hmap_nd : ∀ L : List (Fin m), L.Nodup → (L.map Fin.castSucc).Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a as iha =>
        intro hL
        rw [List.nodup_cons] at hL
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, iha hL.2⟩
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have heq : b = a := Fin.ext (@congrArg (Fin (m + 1)) Nat _ _ Fin.val hba)
        exact hL.1 (heq ▸ hb)
    have hnd_prev := hmap_nd _ (ih (fun i => P i.castSucc))
    cases P (Fin.last m)
    · exact hnd_prev
    · simp only [↓reduceIte, List.nodup_append]
      refine ⟨hnd_prev, by simp, fun u hu v hv heq => ?_⟩
      simp only [List.mem_singleton] at hv; subst hv; subst heq
      rcases List.mem_map.mp hu with ⟨i, _, hi⟩
      have := congrArg Fin.val hi; dsimp [Fin.castSucc, Fin.last] at this; omega

private theorem idxListOfPred_zero_len {m : Nat} (v : Fin m → Fin 3) :
    (idxListOfPred (fun j => v j == 0)).length + suppCount v = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [idxListOfPred, suppCount]
    have hprev := ih (fun i => v i.castSucc)
    by_cases hv : v (Fin.last m) = 0
    · simp only [hv, beq_self_eq_true, ↓reduceIte, List.length_append, List.length_map, List.length_singleton]
      omega
    · simp only [beq_eq_false_iff_ne.mpr hv, hv, Bool.false_eq_true, ↓reduceIte, List.length_map]
      omega

private theorem idxListOfPred_supp_len {m : Nat} (v : Fin m → Fin 3) :
    (idxListOfPred (fun j => v j != 0)).length = suppCount v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [idxListOfPred, suppCount]
    have hprev := ih (fun i => v i.castSucc)
    by_cases hv : v (Fin.last m) = 0
    · simp only [hv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_map]; omega
    · simp only [bne_iff_ne, ne_eq, hv, not_false_eq_true, ↓reduceIte, List.length_append,
                 List.length_map, List.length_singleton]; omega

/-- Restricting a sum over `Fin m` to a duplicate-free list `L : List (Fin m)` equals summing over `Fin L.length`! -/
private theorem finSum3_over_subset {m : Nat} (L : List (Fin m)) (hnd : L.Nodup)
    (g : Fin m → Fin 3) (hzero : ∀ j : Fin m, j ∉ L → g j = 0) :
    finSum3 g = finSum3 (fun t : Fin L.length => g (L[t.val]'t.isLt)) := by
  -- Prove by induction on L using finSum3_single decomposition!
  have hdecomp : ∀ (S : List (Fin m)), S.Nodup →
      finSum3 (fun j : Fin m => if j ∈ S then g j else 0) =
      finSum3 (fun t : Fin S.length => g (S[t.val]'t.isLt)) := by
    intro S; induction S with
    | nil =>
      intro _
      rw [finSum3_congr (g := fun _ => 0) (fun _ => by simp), finSum3_zero]; rfl
    | cons a as ih =>
      intro hSnd
      rw [List.nodup_cons] at hSnd
      have hsplit : ∀ j : Fin m, (if j ∈ a :: as then g j else 0) =
          (if j = a then g a else 0) + (if j ∈ as then g j else 0) := by
        intro j
        by_cases hja : j = a
        · subst hja; simp only [List.mem_cons_self, hSnd.1, ↓reduceIte, f3_add_zero]
        · simp only [List.mem_cons, hja, false_or, ↓reduceIte, f3_zero_add]
      rw [finSum3_congr hsplit, finSum3_add, finSum3_single a (g a), ih hSnd.2]
      -- Now match finSum3 on Fin (as.length + 1) with pivot 0!
      have hpiv := finSum3_split_pivot (n := as.length) (0 : Fin (as.length + 1))
        (fun t : Fin (as.length + 1) => g ((a :: as)[t.val]'t.isLt))
      change g a + finSum3 (fun t : Fin as.length => g (as[t.val]'t.isLt)) =
             finSum3 (fun t : Fin (as.length + 1) => g ((a :: as)[t.val]'t.isLt))
      rw [hpiv]
      exact congrArg (g a + ·) (finSum3_congr fun t => by
        have hskip : (skipIdx (0 : Fin (as.length + 1)) t).val = t.val + 1 := by
          unfold skipIdx
          have hnot : ¬ t.val < (0 : Fin (as.length + 1)).val := by dsimp; omega
          simp only [hnot, ↓reduceDIte]
        simp only [hskip, List.getElem_cons_succ])
  rw [← hdecomp L hnd]
  apply finSum3_congr; intro j
  by_cases hj : j ∈ L
  · simp only [hj, ↓reduceIte]
  · simp only [hj, ↓reduceIte]; exact hzero j hj

/-- Auxiliary: lift a vector `w : Fin L.length → Fin 3` supported on a duplicate-free list `L` to `Fin m → Fin 3`. -/
private def liftFromList {m : Nat} : ∀ (L : List (Fin m)), (Fin L.length → Fin 3) → Fin m → Fin 3
  | [], _, _ => 0
  | a :: as, w, j =>
      if j = a then w ⟨0, by simp⟩
      else liftFromList as (fun t => w ⟨t.val + 1, by simp⟩) j

private theorem liftFromList_zero_outside {m : Nat} :
    ∀ (L : List (Fin m)) (w : Fin L.length → Fin 3) (j : Fin m), j ∉ L → liftFromList L w j = 0
  | [], _, _, _ => rfl
  | a :: as, w, j, hnot => by
      have hja : j ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
      have hjas : j ∉ as := fun h => hnot (List.mem_cons_of_mem a h)
      simp only [liftFromList, hja, ↓reduceIte]
      exact liftFromList_zero_outside as _ j hjas

private theorem liftFromList_getElem {m : Nat} :
    ∀ (L : List (Fin m)) (_hnd : L.Nodup) (w : Fin L.length → Fin 3) (t : Fin L.length),
      liftFromList L w (L[t.val]'t.isLt) = w t
  | [], _, _, t => Fin.elim0 t
  | a :: as, hnd, w, ⟨tv, htv⟩ => by
      rw [List.nodup_cons] at hnd
      cases tv with
      | zero => simp [liftFromList]
      | succ k =>
        have hklt : k < as.length := by simp at htv; omega
        have hmem : as[k]'hklt ∈ as := List.getElem_mem ..
        have hne : as[k]'hklt ≠ a := fun h => hnd.1 (h ▸ hmem)
        simp only [List.getElem_cons_succ, liftFromList, hne, ↓reduceIte]
        exact liftFromList_getElem as hnd.2 (fun u => w ⟨u.val + 1, by simp⟩) ⟨k, hklt⟩

/-- **MAX-SUPPORT KERNEL LEMMA (`f3_max_support_kernel`):**
    For any `r₁` linear functionals `f : Fin r₁ → Fin m → Fin 3` with `r₁ ≤ m`, there exists a
    kernel vector `v : Fin m → Fin 3` (`∀ k, ∑_j f k j * v j = 0`) with `m - r₁ ≤ suppCount v`! -/
theorem f3_max_support_kernel {r₁ m : Nat} (f : Fin r₁ → Fin m → Fin 3) :
    ∃ v : Fin m → Fin 3,
      (∀ k : Fin r₁, finSum3 (fun j => f k j * v j) = 0) ∧
      m ≤ r₁ + suppCount v := by
  -- Prove by upward induction on `d` that we can reach either `m ≤ r₁ + suppCount v` or `d ≤ suppCount v`!
  have hstep : ∀ d : Nat, ∃ v : Fin m → Fin 3,
      (∀ k : Fin r₁, finSum3 (fun j => f k j * v j) = 0) ∧
      (m ≤ r₁ + suppCount v ∨ d ≤ suppCount v) := by
    intro d; induction d with
    | zero =>
      refine ⟨fun _ => 0, fun k => ?_, Or.inr (Nat.zero_le _)⟩
      rw [finSum3_congr (g := fun _ => 0) (fun j => f3_mul_zero _)]
      exact finSum3_zero m
    | succ d ih =>
      obtain ⟨v, hv_ker, hv_or⟩ := ih
      rcases hv_or with hdone | hge
      · exact ⟨v, hv_ker, Or.inl hdone⟩
      · by_cases hdone : m ≤ r₁ + suppCount v
        · exact ⟨v, hv_ker, Or.inl hdone⟩
        · -- Then r₁ < m - suppCount v = |zero set of v|!
          let Z := idxListOfPred (fun j : Fin m => v j == 0)
          have hZ_nd : Z.Nodup := idxListOfPred_nodup _
          have hZ_len : Z.length + suppCount v = m := idxListOfPred_zero_len v
          have hRC : r₁ < Z.length := by omega
          let M : Fin r₁ → Fin Z.length → Fin 3 := fun k t => f k (Z[t.val]'t.isLt)
          obtain ⟨w0, ⟨t0, ht0⟩, hw0_ker⟩ := f3_rank_nullity r₁ Z.length hRC M
          let w := liftFromList Z w0
          have hw_out : ∀ j : Fin m, v j ≠ 0 → w j = 0 := fun j hvj =>
            liftFromList_zero_outside Z w0 j (fun hmem => by
              have hb := (idxListOfPred_mem (fun j => v j == 0) j).mp hmem
              exact hvj (beq_iff_eq.mp hb))
          have hw_ker : ∀ k : Fin r₁, finSum3 (fun j => f k j * w j) = 0 := by
            intro k
            rw [finSum3_over_subset Z hZ_nd (fun j => f k j * w j) (fun j hnot => by
              dsimp only [w]; rw [liftFromList_zero_outside Z w0 j hnot, f3_mul_zero])]
            have hcong : finSum3 (fun t : Fin Z.length => f k (Z[t.val]'t.isLt) * w (Z[t.val]'t.isLt)) =
                         finSum3 (fun t : Fin Z.length => M k t * w0 t) :=
              finSum3_congr (fun t => by dsimp only [w, M]; rw [liftFromList_getElem Z hZ_nd w0 t])
            rw [hcong]
            exact hw0_ker k
          have hw_ne : ∃ j : Fin m, w j ≠ 0 :=
            ⟨Z[t0.val]'t0.isLt, by dsimp only [w]; rwa [liftFromList_getElem Z hZ_nd w0 t0]⟩
          have hw_pos : 0 < suppCount w := suppCount_pos_of_ne_zero hw_ne
          refine ⟨fun j => v j + w j, fun k => ?_, Or.inr ?_⟩
          · rw [finSum3_congr (fun j => f3_mul_add ..), finSum3_add, hv_ker k, hw_ker k, f3_zero_add]
          · rw [suppCount_add_disjoint v w hw_out]; omega
  obtain ⟨v, hv_ker, hv_or⟩ := hstep m
  refine ⟨v, hv_ker, ?_⟩
  rcases hv_or with h1 | h2
  · exact h1
  · omega

/-- **TAO'S DIAGONAL SLICE-RANK THEOREM OVER `𝔽₃` (`f3_diagonal_slice_rank_ge`):**
    If a diagonal 3-tensor `D(a, b, c) = if a = b ∧ b = c then d a else 0` (`∀ a, d a ≠ 0`)
    equals a sum of `r₁` type-1, `r₂` type-2, and `r₃` type-3 slices over `𝔽₃`, then:
      `m ≤ r₁ + r₂ + r₃`! -/
theorem f3_diagonal_slice_rank_ge {m r₁ r₂ r₃ : Nat}
    (d : Fin m → Fin 3) (hd : ∀ a : Fin m, d a ≠ 0)
    (f₁ : Fin r₁ → Fin m → Fin 3) (g₁ : Fin r₁ → Fin m → Fin m → Fin 3)
    (f₂ : Fin r₂ → Fin m → Fin 3) (g₂ : Fin r₂ → Fin m → Fin m → Fin 3)
    (f₃ : Fin r₃ → Fin m → Fin 3) (g₃ : Fin r₃ → Fin m → Fin m → Fin 3)
    (hdecomp : ∀ a b c : Fin m,
      (if a = b ∧ b = c then d a else 0) =
      finSum3 (fun k => f₁ k a * g₁ k b c) +
      finSum3 (fun k => f₂ k b * g₂ k a c) +
      finSum3 (fun k => f₃ k c * g₃ k a b)) :
    m ≤ r₁ + r₂ + r₃ := by
  obtain ⟨v, hv_ker, hv_supp⟩ := f3_max_support_kernel f₁
  -- Contract the tensor identity with v on coordinate a!
  -- Define U : Fin (r₂ + r₃) → Fin m → Fin 3 and V : Fin (r₂ + r₃) → Fin m → Fin 3
  let U : Fin (r₂ + r₃) → Fin m → Fin 3 := fun idx b =>
    if h : idx.val < r₂ then f₂ ⟨idx.val, h⟩ b
    else finSum3 (fun a => v a * g₃ ⟨idx.val - r₂, by omega⟩ a b)
  let V : Fin (r₂ + r₃) → Fin m → Fin 3 := fun idx c =>
    if h : idx.val < r₂ then finSum3 (fun a => v a * g₂ ⟨idx.val, h⟩ a c)
    else f₃ ⟨idx.val - r₂, by omega⟩ c
  have hmat : ∀ b c : Fin m,
      (if b = c then v b * d b else 0) = finSum3 (fun idx : Fin (r₂ + r₃) => U idx b * V idx c) := by
    intro b c
    have hL : finSum3 (fun a : Fin m => v a * (if a = b ∧ b = c then d a else 0)) =
        if b = c then v b * d b else 0 := by
      by_cases hbc : b = c
      · subst hbc
        rw [finSum3_congr (g := fun a => if a = b then v b * d b else 0) (fun a => by
              by_cases hab : a = b
              · subst hab; simp only [and_self, ↓reduceIte]
              · simp only [hab, false_and, ↓reduceIte, f3_mul_zero]),
            finSum3_single b (v b * d b)]
        simp only [↓reduceIte]
      · rw [finSum3_congr (g := fun _ => 0) (fun a => by
              simp only [hbc, and_false, ↓reduceIte, f3_mul_zero]),
            finSum3_zero]
        simp only [hbc, ↓reduceIte]
    rw [← hL]
    rw [finSum3_congr (fun a => by rw [hdecomp a b c, f3_mul_add, f3_mul_add]), finSum3_add, finSum3_add]
    -- Term 1 vanishes identically because v ∈ ker(f₁)!
    have ht1 : finSum3 (fun a => v a * finSum3 (fun k : Fin r₁ => f₁ k a * g₁ k b c)) = 0 := by
      rw [finSum3_congr (fun a => (finSum3_mul_left (v a) _).symm), finSum3_swap]
      rw [finSum3_congr (g := fun _ => 0) (fun k => by
        rw [finSum3_congr (fun a => by
              calc v a * (f₁ k a * g₁ k b c) = (f₁ k a * v a) * g₁ k b c := by
                    rw [← f3_mul_assoc, f3_mul_comm (v a) (f₁ k a)]),
            finSum3_mul_right, hv_ker k, f3_zero_mul])]
      exact finSum3_zero r₁
    -- Term 2 = ∑_{k < r₂} f₂ k b * (∑_a v a * g₂ k a c)
    have ht2 : finSum3 (fun a => v a * finSum3 (fun k : Fin r₂ => f₂ k b * g₂ k a c)) =
        finSum3 (fun k : Fin r₂ => f₂ k b * finSum3 (fun a => v a * g₂ k a c)) := by
      rw [finSum3_congr (fun a => (finSum3_mul_left (v a) _).symm), finSum3_swap]
      apply finSum3_congr; intro k
      rw [← finSum3_mul_left]
      apply finSum3_congr; intro a
      rw [← f3_mul_assoc, f3_mul_comm (v a) (f₂ k b), f3_mul_assoc]
    -- Term 3 = ∑_{k < r₃} (∑_a v a * g₃ k a b) * f₃ k c
    have ht3 : finSum3 (fun a => v a * finSum3 (fun k : Fin r₃ => f₃ k c * g₃ k a b)) =
        finSum3 (fun k : Fin r₃ => finSum3 (fun a => v a * g₃ k a b) * f₃ k c) := by
      rw [finSum3_congr (fun a => (finSum3_mul_left (v a) _).symm), finSum3_swap]
      apply finSum3_congr; intro k
      rw [← finSum3_mul_right]
      apply finSum3_congr; intro a
      rw [← f3_mul_assoc, f3_mul_comm (v a) (f₃ k c), f3_mul_assoc, f3_mul_comm (f₃ k c)]
    rw [ht1, f3_zero_add, ht2, ht3, finSum3_append]
    congr 1
    · apply finSum3_congr; intro k
      dsimp only [U, V]; simp only [k.isLt, ↓reduceDIte]
    · apply finSum3_congr; intro k
      dsimp only [U, V]
      have hnot : ¬ (r₂ + k.val < r₂) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  -- Prove suppCount v ≤ r₂ + r₃ by rank-nullity on the support S of v!
  have hsupp_le : suppCount v ≤ r₂ + r₃ := by
    by_cases hle : suppCount v ≤ r₂ + r₃
    · exact hle
    · exfalso
      let S := idxListOfPred (fun b : Fin m => v b != 0)
      have hS_nd : S.Nodup := idxListOfPred_nodup _
      have hS_len : S.length = suppCount v := idxListOfPred_supp_len v
      have hRC : r₂ + r₃ < S.length := by omega
      obtain ⟨w0, ⟨t0, ht0⟩, hw0_ker⟩ :=
        f3_rank_nullity (r₂ + r₃) S.length hRC (fun idx t => U idx (S[t.val]'t.isLt))
      let w := liftFromList S w0
      let b0 : Fin m := S[t0.val]'t0.isLt
      have hb0_mem : b0 ∈ S := List.getElem_mem ..
      have hvb0 : v b0 ≠ 0 := bne_iff_ne.mp ((idxListOfPred_mem (fun b => v b != 0) b0).mp hb0_mem)
      have hwb0 : w b0 ≠ 0 := by dsimp only [w, b0]; rwa [liftFromList_getElem S hS_nd w0 t0]
      -- Compute ∑_b w b * (if b = b0 then v b * d b else 0) two ways!
      have hway1 : finSum3 (fun b : Fin m => w b * (if b = b0 then v b * d b else 0)) =
          w b0 * (v b0 * d b0) := by
        rw [finSum3_congr (g := fun b => if b = b0 then w b0 * (v b0 * d b0) else 0) (fun b => by
              by_cases hb : b = b0
              · subst hb; simp only [↓reduceIte]
              · simp only [hb, ↓reduceIte, f3_mul_zero]),
            finSum3_single b0 _]
      have hway2 : finSum3 (fun b : Fin m => w b * (if b = b0 then v b * d b else 0)) = 0 := by
        rw [finSum3_congr (fun b => by rw [hmat b b0, ← finSum3_mul_left]), finSum3_swap]
        rw [finSum3_congr (g := fun _ => 0) (fun idx => by
          rw [finSum3_congr (fun b => by
                calc w b * (U idx b * V idx b0) = (U idx b * w b) * V idx b0 := by
                      rw [← f3_mul_assoc, f3_mul_comm (w b) (U idx b)]),
              finSum3_mul_right]
          have hsumU : finSum3 (fun b => U idx b * w b) = 0 := by
            rw [finSum3_over_subset S hS_nd (fun b => U idx b * w b) (fun b hnot => by
              dsimp only [w]; rw [liftFromList_zero_outside S w0 b hnot, f3_mul_zero])]
            have hcong : finSum3 (fun t : Fin S.length => U idx (S[t.val]'t.isLt) * w (S[t.val]'t.isLt)) =
                         finSum3 (fun t : Fin S.length => U idx (S[t.val]'t.isLt) * w0 t) :=
              finSum3_congr (fun t => by dsimp only [w]; rw [liftFromList_getElem S hS_nd w0 t])
            rw [hcong]
            exact hw0_ker idx
          rw [hsumU, f3_zero_mul])]
        exact finSum3_zero (r₂ + r₃)
      have hne0 : w b0 * (v b0 * d b0) ≠ 0 := f3_mul_ne_zero hwb0 (f3_mul_ne_zero hvb0 (hd b0))
      rw [hway1] at hway2
      exact hne0 hway2
  omega

/-! ### Part 4: Ellenberg–Gijswijt Polynomial Expansion & Monomial Degree Chernoff Bound -/

/-- Exact `Fin 3` exponentiation `a^e` for `e : Fin 3`. -/
def pow3 (a e : Fin 3) : Fin 3 :=
  match e.val with
  | 0 => 1
  | 1 => a
  | _ => a * a

/-- Single-coordinate coefficients of `1 - (a + b + c)^2` over `𝔽₃`. -/
def coeff1 (ex ey ez : Fin 3) : Fin 3 :=
  match ex.val, ey.val, ez.val with
  | 0, 0, 0 => 1
  | 2, 0, 0 => 2
  | 0, 2, 0 => 2
  | 0, 0, 2 => 2
  | 1, 1, 0 => 1
  | 1, 0, 1 => 1
  | 0, 1, 1 => 1
  | _, _, _ => 0

private theorem coeff1_expand (a b c : Fin 3) :
    (1 : Fin 3) - (a + b + c) * (a + b + c) =
      finSum3 (fun ex : Fin 3 =>
        finSum3 (fun ey : Fin 3 =>
          finSum3 (fun ez : Fin 3 => coeff1 ex ey ez * pow3 a ex * pow3 b ey * pow3 c ez))) := by
  revert a b c; decide

private theorem coeff1_deg_le_two {ex ey ez : Fin 3} (h : coeff1 ex ey ez ≠ 0) :
    ex.val + ey.val + ez.val ≤ 2 := by
  revert ex ey ez h; decide

/-- Base-3 digit degree `∑_{i < n} digit_i(code)` for `code ∈ {0, ..., 3^n - 1}`. -/
def degMono : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, code => code % 3 + degMono n (code / 3)

/-- Monomial evaluation `x^{code} = ∏_{i < n} x_i^{digit_i(code)}` over `𝔽₃`. -/
def evalMono : ∀ (n : Nat), Nat → (Fin n → Fin 3) → Fin 3
  | 0, _, _ => 1
  | n + 1, code, x =>
      pow3 (x (Fin.last n)) ⟨code % 3, Nat.mod_lt _ (by decide)⟩ *
      evalMono n (code / 3) (fun i => x i.castSucc)

/-- Product coefficient `C_n(α, β, γ)` of `∏_{i<n} (1 - (x_i + y_i + z_i)^2)` in base-3 codes. -/
def coeffN : Nat → Nat → Nat → Nat → Fin 3
  | 0, _, _, _ => 1
  | n + 1, α, β, γ =>
      coeff1 ⟨α % 3, Nat.mod_lt _ (by decide)⟩
             ⟨β % 3, Nat.mod_lt _ (by decide)⟩
             ⟨γ % 3, Nat.mod_lt _ (by decide)⟩ *
      coeffN n (α / 3) (β / 3) (γ / 3)

private theorem coeffN_deg_bound : ∀ (n α β γ : Nat),
    coeffN n α β γ ≠ 0 → degMono n α + degMono n β + degMono n γ ≤ 2 * n
  | 0, _, _, _, _ => by simp [degMono]
  | n + 1, α, β, γ, hne => by
      simp only [coeffN] at hne
      have h1 : coeff1 ⟨α % 3, Nat.mod_lt _ (by decide)⟩
                       ⟨β % 3, Nat.mod_lt _ (by decide)⟩
                       ⟨γ % 3, Nat.mod_lt _ (by decide)⟩ ≠ 0 := fun h => by
        rw [h, f3_zero_mul] at hne; exact hne rfl
      have h2 : coeffN n (α / 3) (β / 3) (γ / 3) ≠ 0 := fun h => by
        rw [h, f3_mul_zero] at hne; exact hne rfl
      have hd1 := coeff1_deg_le_two h1
      have hd2 := coeffN_deg_bound n (α / 3) (β / 3) (γ / 3) h2
      simp only [degMono]; dsimp at hd1; omega

private theorem finSum3_cast {a b : Nat} (h : a = b) (f : Fin a → Fin 3) :
    finSum3 f = finSum3 (fun k : Fin b => f ⟨k.val, h ▸ k.isLt⟩) := by
  cases h; rfl

/-- Helper: summing `f : Fin (3^(n+1)) → Fin 3` splits as `∑_{r : Fin 3} ∑_{q : Fin (3^n)} f(3*q + r)`. -/
private theorem finSum3_mul3 {N : Nat} (f : Fin (3 * N) → Fin 3) :
    finSum3 f = finSum3 (fun r : Fin 3 => finSum3 (fun q : Fin N => f ⟨q.val * 3 + r.val, by omega⟩)) := by
  induction N with
  | zero =>
    simp only [finSum3]
    exact (finSum3_zero 3).symm
  | succ N ih =>
    have hsplit := finSum3_append (a := 3 * N) (b := 3)
      (fun k : Fin (3 * N + 3) => f ⟨k.val, by omega⟩)
    have heqL := finSum3_cast (show 3 * (N + 1) = 3 * N + 3 by omega) f
    rw [heqL, hsplit, ih (fun k => f ⟨k.val, by omega⟩)]
    rw [← finSum3_add]
    apply finSum3_congr; intro r
    change finSum3 (fun q : Fin N => f ⟨q.val * 3 + r.val, by omega⟩) + f ⟨3 * N + r.val, by omega⟩ =
           finSum3 (fun q : Fin N => f ⟨q.val * 3 + r.val, by omega⟩) + f ⟨N * 3 + r.val, by omega⟩
    congr 2; apply Fin.ext; dsimp; omega

private theorem finSum3_pow3_succ (n : Nat) (f : Fin (3 ^ (n + 1)) → Fin 3) :
    finSum3 f = finSum3 (fun r : Fin 3 =>
      finSum3 (fun q : Fin (3 ^ n) => f ⟨q.val * 3 + r.val, by
        have := q.isLt; have := r.isLt; rw [Nat.pow_succ]; omega⟩)) := by
  have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [finSum3_cast h3 f, finSum3_mul3]

/-- Exact polynomial expansion of `∏_{i < n} (1 - (x_i + y_i + z_i)²)` over `Fin (3^n)³`! -/
private theorem eg_poly_expand : ∀ (n : Nat) (x y z : Fin n → Fin 3),
    finProd3 (fun i => (1 : Fin 3) - (x i + y i + z i) * (x i + y i + z i)) =
      finSum3 (fun α : Fin (3 ^ n) =>
        finSum3 (fun β : Fin (3 ^ n) =>
          finSum3 (fun γ : Fin (3 ^ n) =>
            coeffN n α.val β.val γ.val * evalMono n α.val x * evalMono n β.val y * evalMono n γ.val z)))
  | 0, _, _, _ => by simp [finProd3, finSum3, coeffN, evalMono]
  | n + 1, x, y, z => by
      simp only [finProd3]
      rw [eg_poly_expand n (fun i => x i.castSucc) (fun i => y i.castSucc) (fun i => z i.castSucc),
          coeff1_expand (x (Fin.last n)) (y (Fin.last n)) (z (Fin.last n))]
      -- Expand RHS via finSum3_pow3_succ on α, β, γ!
      conv =>
        rhs
        rw [finSum3_pow3_succ n]
      -- Push inner sums & match!
      have hR : finSum3 (fun ra : Fin 3 =>
          finSum3 (fun qa : Fin (3 ^ n) =>
            finSum3 (fun β : Fin (3 ^ (n + 1)) =>
              finSum3 (fun γ : Fin (3 ^ (n + 1)) =>
                coeffN (n + 1) (qa.val * 3 + ra.val) β.val γ.val *
                evalMono (n + 1) (qa.val * 3 + ra.val) x *
                evalMono (n + 1) β.val y *
                evalMono (n + 1) γ.val z)))) =
          (finSum3 (fun qa : Fin (3 ^ n) => finSum3 (fun qb : Fin (3 ^ n) => finSum3 (fun qc : Fin (3 ^ n) =>
            coeffN n qa.val qb.val qc.val *
            evalMono n qa.val (fun i => x i.castSucc) *
            evalMono n qb.val (fun i => y i.castSucc) *
            evalMono n qc.val (fun i => z i.castSucc))))) *
          (finSum3 (fun ra : Fin 3 => finSum3 (fun rb : Fin 3 => finSum3 (fun rc : Fin 3 =>
            coeff1 ra rb rc * pow3 (x (Fin.last n)) ra * pow3 (y (Fin.last n)) rb * pow3 (z (Fin.last n)) rc)))) := by
        -- Expand β and γ via finSum3_pow3_succ, then pull out common factor!
        have hstep1 : ∀ (ra : Fin 3) (qa : Fin (3 ^ n)),
            finSum3 (fun β : Fin (3 ^ (n + 1)) =>
              finSum3 (fun γ : Fin (3 ^ (n + 1)) =>
                coeffN (n + 1) (qa.val * 3 + ra.val) β.val γ.val *
                evalMono (n + 1) (qa.val * 3 + ra.val) x *
                evalMono (n + 1) β.val y *
                evalMono (n + 1) γ.val z)) =
            finSum3 (fun rb : Fin 3 => finSum3 (fun rc : Fin 3 =>
              (coeff1 ra rb rc * pow3 (x (Fin.last n)) ra * pow3 (y (Fin.last n)) rb * pow3 (z (Fin.last n)) rc) *
              finSum3 (fun qb : Fin (3 ^ n) => finSum3 (fun qc : Fin (3 ^ n) =>
                coeffN n qa.val qb.val qc.val *
                evalMono n qa.val (fun i => x i.castSucc) *
                evalMono n qb.val (fun i => y i.castSucc) *
                evalMono n qc.val (fun i => z i.castSucc))))) := by
          intro ra qa
          rw [finSum3_pow3_succ n]
          apply finSum3_congr; intro rb
          rw [finSum3_congr (fun qb => finSum3_pow3_succ n _), finSum3_swap]
          apply finSum3_congr; intro rc
          rw [← finSum3_mul_left]
          apply finSum3_congr; intro qb
          rw [← finSum3_mul_left]
          apply finSum3_congr; intro qc
          have hdiv : ∀ (q : Fin (3 ^ n)) (r : Fin 3), (q.val * 3 + r.val) / 3 = q.val := fun q r => by
            have := r.isLt; omega
          have hmod : ∀ (q : Fin (3 ^ n)) (r : Fin 3), (q.val * 3 + r.val) % 3 = r.val := fun q r => by
            have := r.isLt; omega
          have hfin : ∀ (q : Fin (3 ^ n)) (r : Fin 3),
              (⟨(q.val * 3 + r.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = r := fun q r =>
            Fin.ext (hmod q r)
          simp only [coeffN, evalMono, hdiv, hfin]
          generalize coeff1 ra rb rc = c1
          generalize coeffN n qa.val qb.val qc.val = cn
          generalize pow3 (x (Fin.last n)) ra = px
          generalize pow3 (y (Fin.last n)) rb = py
          generalize pow3 (z (Fin.last n)) rc = pz
          generalize evalMono n qa.val (fun i => x i.castSucc) = ex
          generalize evalMono n qb.val (fun i => y i.castSucc) = ey
          generalize evalMono n qc.val (fun i => z i.castSucc) = ez
          revert c1 cn px py pz ex ey ez; decide
        rw [finSum3_congr (fun ra => finSum3_congr (fun qa => hstep1 ra qa))]
        -- Swap qa outside ra, rb, rc and factor!
        rw [finSum3_swap]
        rw [← finSum3_mul_right]
        apply finSum3_congr; intro qa
        rw [← finSum3_mul_left]
        apply finSum3_congr; intro ra
        rw [f3_mul_comm, ← finSum3_mul_right]
        apply finSum3_congr; intro rb
        rw [← finSum3_mul_right]
      rw [hR]

/-- Exact monomial count `M(n, d) = #{α < 3^n | degMono n α ≤ d}`. -/
def monoList (n d : Nat) : List (Fin (3 ^ n)) :=
  idxListOfPred (fun α : Fin (3 ^ n) => decide (degMono n α.val ≤ d))

def monoCount (n d : Nat) : Nat := (monoList n d).length

/-- **ELLENBERG–GIJSWIJT SLICE-RANK UPPER BOUND (`tricolored_sumfree_le_3_monoCount`):**
    For EVERY `n ≥ 0` and EVERY tricolored sum-free family `(X, Y, Z)` of size `m` in `𝔽₃ⁿ`
    (`∀ a b c : Fin m, (∀ i, X a i + Y b i + Z c i = 0) ↔ a = b ∧ b = c`),
      `m ≤ 3 * monoCount n (2 * n / 3)`! -/
theorem tricolored_sumfree_le_3_monoCount {n m : Nat}
    (X Y Z : Fin m → Fin n → Fin 3)
    (htri : ∀ a b c : Fin m, (∀ i : Fin n, X a i + Y b i + Z c i = 0) ↔ a = b ∧ b = c) :
    m ≤ 3 * monoCount n (2 * n / 3) := by
  let d := 2 * n / 3
  let L := monoList n d
  have hL_nd : L.Nodup := idxListOfPred_nodup _
  have hL_mem : ∀ α : Fin (3 ^ n), α ∈ L ↔ degMono n α.val ≤ d := fun α => by
    dsimp only [L, monoList]
    rw [idxListOfPred_mem, decide_eq_true_eq]
  let r := L.length
  let f₁ : Fin r → Fin m → Fin 3 := fun k a => evalMono n (L[k.val]'k.isLt).val (X a)
  let g₁ : Fin r → Fin m → Fin m → Fin 3 := fun k b c =>
    finSum3 (fun β : Fin (3 ^ n) => finSum3 (fun γ : Fin (3 ^ n) =>
      coeffN n (L[k.val]'k.isLt).val β.val γ.val * evalMono n β.val (Y b) * evalMono n γ.val (Z c)))
  let f₂ : Fin r → Fin m → Fin 3 := fun k b => evalMono n (L[k.val]'k.isLt).val (Y b)
  let g₂ : Fin r → Fin m → Fin m → Fin 3 := fun k a c =>
    finSum3 (fun α : Fin (3 ^ n) => finSum3 (fun γ : Fin (3 ^ n) =>
      if d < degMono n α.val then
        coeffN n α.val (L[k.val]'k.isLt).val γ.val * evalMono n α.val (X a) * evalMono n γ.val (Z c)
      else 0))
  let f₃ : Fin r → Fin m → Fin 3 := fun k c => evalMono n (L[k.val]'k.isLt).val (Z c)
  let g₃ : Fin r → Fin m → Fin m → Fin 3 := fun k a b =>
    finSum3 (fun α : Fin (3 ^ n) => finSum3 (fun β : Fin (3 ^ n) =>
      if d < degMono n α.val ∧ d < degMono n β.val then
        coeffN n α.val β.val (L[k.val]'k.isLt).val * evalMono n α.val (X a) * evalMono n β.val (Y b)
      else 0))
  have hdecomp : ∀ a b c : Fin m,
      (if a = b ∧ b = c then (1 : Fin 3) else 0) =
      finSum3 (fun k => f₁ k a * g₁ k b c) +
      finSum3 (fun k => f₂ k b * g₂ k a c) +
      finSum3 (fun k => f₃ k c * g₃ k a b) := by
    intro a b c
    have hind : (if a = b ∧ b = c then (1 : Fin 3) else 0) =
        finProd3 (fun i => (1 : Fin 3) - (X a i + Y b i + Z c i) * (X a i + Y b i + Z c i)) := by
      rw [finProd3_indicator]
      split
      · next h =>
        split
        · rfl
        · next hnot => exact absurd ((htri a b c).mpr h) hnot
      · next h =>
        split
        · next hall => exact absurd ((htri a b c).mp hall) h
        · rfl
    rw [hind, eg_poly_expand n (X a) (Y b) (Z c)]
    -- Partition the triple sum over (α, β, γ) into 3 disjoint buckets!
    let term : Fin (3 ^ n) → Fin (3 ^ n) → Fin (3 ^ n) → Fin 3 := fun α β γ =>
      coeffN n α.val β.val γ.val * evalMono n α.val (X a) * evalMono n β.val (Y b) * evalMono n γ.val (Z c)
    have hsplit_term : ∀ α β γ : Fin (3 ^ n), term α β γ =
        (if degMono n α.val ≤ d then term α β γ else 0) +
        (if d < degMono n α.val ∧ degMono n β.val ≤ d then term α β γ else 0) +
        (if d < degMono n α.val ∧ d < degMono n β.val ∧ degMono n γ.val ≤ d then term α β γ else 0) := by
      intro α β γ
      by_cases h1 : degMono n α.val ≤ d
      · have hn1 : ¬ (d < degMono n α.val) := by omega
        simp only [h1, hn1, false_and, ↓reduceIte, f3_add_zero]
      · have hg1 : d < degMono n α.val := by omega
        by_cases h2 : degMono n β.val ≤ d
        · have hn2 : ¬ (d < degMono n β.val) := by omega
          simp only [h1, hg1, h2, hn2, true_and, false_and, ↓reduceIte, f3_zero_add, f3_add_zero]
        · have hg2 : d < degMono n β.val := by omega
          by_cases h3 : degMono n γ.val ≤ d
          · simp only [h1, h2, hg1, hg2, h3, true_and, and_false, ↓reduceIte, f3_zero_add]
          · simp only [h1, h2, h3, hg1, hg2, and_false, ↓reduceIte, f3_zero_add]
            -- Must have coeffN = 0 since deg α + deg β + deg γ ≥ 3*(d+1) > 2*n!
            by_cases hc : coeffN n α.val β.val γ.val = 0
            · dsimp only [term]; rw [hc, f3_zero_mul, f3_zero_mul, f3_zero_mul]
            · exfalso
              have hle := coeffN_deg_bound n α.val β.val γ.val hc
              dsimp only [d] at h1 h2 h3; omega
    -- Push the 3-way split through the triple finSum3!
    have hsum_split :
        finSum3 (fun α => finSum3 (fun β => finSum3 (fun γ => term α β γ))) =
        finSum3 (fun α => finSum3 (fun β => finSum3 (fun γ => if degMono n α.val ≤ d then term α β γ else 0))) +
        finSum3 (fun α => finSum3 (fun β => finSum3 (fun γ => if d < degMono n α.val ∧ degMono n β.val ≤ d then term α β γ else 0))) +
        finSum3 (fun α => finSum3 (fun β => finSum3 (fun γ => if d < degMono n α.val ∧ d < degMono n β.val ∧ degMono n γ.val ≤ d then term α β γ else 0))) := by
      rw [finSum3_congr (fun α => finSum3_congr (fun β => finSum3_congr (fun γ => hsplit_term α β γ)))]
      simp only [finSum3_add]
    rw [hsum_split]
    congr 1
    · congr 1
      · -- Bucket 1: sum over α ∈ L!
        rw [finSum3_over_subset L hL_nd _ (fun α hnot => by
          have hgt : ¬ (degMono n α.val ≤ d) := fun h => hnot ((hL_mem α).mpr h)
          rw [finSum3_congr (g := fun _ => 0) (fun β => by
            rw [finSum3_congr (g := fun _ => 0) (fun γ => by simp only [hgt, ↓reduceIte]), finSum3_zero]),
            finSum3_zero])]
        apply finSum3_congr; intro k
        have hdk : degMono n (L[k.val]'k.isLt).val ≤ d := (hL_mem _).mp (List.getElem_mem ..)
        dsimp only [f₁, g₁, term]
        rw [← finSum3_mul_left]
        apply finSum3_congr; intro β
        rw [← finSum3_mul_left]
        apply finSum3_congr; intro γ
        simp only [hdk, ↓reduceIte]
        generalize coeffN n (L[k.val]'k.isLt).val β.val γ.val = c0
        generalize evalMono n (L[k.val]'k.isLt).val (X a) = ex
        generalize evalMono n β.val (Y b) = ey
        generalize evalMono n γ.val (Z c) = ez
        revert c0 ex ey ez; decide
      · -- Bucket 2: swap β to outermost, sum over β ∈ L!
        rw [finSum3_swap]
        rw [finSum3_over_subset L hL_nd _ (fun β hnot => by
          have hgt : ¬ (degMono n β.val ≤ d) := fun h => hnot ((hL_mem β).mpr h)
          rw [finSum3_congr (g := fun _ => 0) (fun α => by
            rw [finSum3_congr (g := fun _ => 0) (fun γ => by simp only [hgt, and_false, ↓reduceIte]), finSum3_zero]),
            finSum3_zero])]
        apply finSum3_congr; intro k
        have hdk : degMono n (L[k.val]'k.isLt).val ≤ d := (hL_mem _).mp (List.getElem_mem ..)
        dsimp only [f₂, g₂, term]
        rw [← finSum3_mul_left]
        apply finSum3_congr; intro α
        rw [← finSum3_mul_left]
        apply finSum3_congr; intro γ
        by_cases ha : d < degMono n α.val
        · simp only [ha, hdk, and_self, ↓reduceIte]
          generalize coeffN n α.val (L[k.val]'k.isLt).val γ.val = c0
          generalize evalMono n α.val (X a) = ex
          generalize evalMono n (L[k.val]'k.isLt).val (Y b) = ey
          generalize evalMono n γ.val (Z c) = ez
          revert c0 ex ey ez; decide
        · simp only [ha, false_and, ↓reduceIte, f3_mul_zero]
    · -- Bucket 3: swap γ to outermost, sum over γ ∈ L!
      rw [finSum3_congr (fun α => finSum3_swap _), finSum3_swap]
      rw [finSum3_over_subset L hL_nd _ (fun γ hnot => by
        have hgt : ¬ (degMono n γ.val ≤ d) := fun h => hnot ((hL_mem γ).mpr h)
        rw [finSum3_congr (g := fun _ => 0) (fun α => by
          rw [finSum3_congr (g := fun _ => 0) (fun β => by simp only [hgt, and_false, ↓reduceIte]), finSum3_zero]),
          finSum3_zero])]
      apply finSum3_congr; intro k
      have hdk : degMono n (L[k.val]'k.isLt).val ≤ d := (hL_mem _).mp (List.getElem_mem ..)
      dsimp only [f₃, g₃, term]
      rw [← finSum3_mul_left]
      apply finSum3_congr; intro α
      rw [← finSum3_mul_left]
      apply finSum3_congr; intro β
      by_cases hab : d < degMono n α.val ∧ d < degMono n β.val
      · simp only [hab.1, hab.2, hdk, and_self, ↓reduceIte]
        generalize coeffN n α.val β.val (L[k.val]'k.isLt).val = c0
        generalize evalMono n α.val (X a) = ex
        generalize evalMono n β.val (Y b) = ey
        generalize evalMono n (L[k.val]'k.isLt).val (Z c) = ez
        revert c0 ex ey ez; decide
      · have hnot3 : ¬ (d < degMono n α.val ∧ d < degMono n β.val ∧ degMono n (L[k.val]'k.isLt).val ≤ d) :=
          fun h => hab ⟨h.1, h.2.1⟩
        simp only [hab, hnot3, ↓reduceIte, f3_mul_zero]
  have hle := f3_diagonal_slice_rank_ge (fun _ => (1 : Fin 3)) (fun _ => by decide)
    f₁ g₁ f₂ g₂ f₃ g₃ hdecomp
  change m ≤ r + r + r at hle
  change m ≤ 3 * r
  omega

/-! ### Part 5: Exact Pure-`Nat` Chernoff Bound & `3 · (2.75510462)^n` Crowns -/

private def finSumNat : ∀ {n : Nat}, (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => finSumNat (fun i => f i.castSucc) + f (Fin.last _)

private theorem finSumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSumNat f = finSumNat g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumNat, ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem finSumNat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSumNat f ≤ finSumNat g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

private theorem finSumNat_add {n : Nat} (f g : Fin n → Nat) :
    finSumNat (fun i => f i + g i) = finSumNat f + finSumNat g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumNat, ih]; omega

private theorem finSumNat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSumNat (fun i => c * f i) = c * finSumNat f := by
  induction n with
  | zero => simp [finSumNat]
  | succ n ih => simp only [finSumNat, ih, Nat.mul_add]

private theorem finSumNat_cast {a b : Nat} (h : a = b) (f : Fin a → Nat) :
    finSumNat f = finSumNat (fun k : Fin b => f ⟨k.val, h ▸ k.isLt⟩) := by
  cases h; rfl

private theorem finSumNat_append {a b : Nat} (f : Fin (a + b) → Nat) :
    finSumNat f =
      finSumNat (fun i : Fin a => f ⟨i.val, by omega⟩) +
      finSumNat (fun j : Fin b => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero => simp only [finSumNat, Nat.add_zero]; apply finSumNat_congr; intro i; rfl
  | succ b ih =>
    change finSumNat (fun k : Fin (a + b) => f k.castSucc) + f (Fin.last (a + b)) =
           finSumNat (fun i : Fin a => f ⟨i.val, by omega⟩) +
           (finSumNat (fun j : Fin b => f ⟨a + j.val, by omega⟩) + f ⟨a + b, by omega⟩)
    rw [ih (fun k => f k.castSucc)]
    have h1 : (fun i : Fin a => f (⟨i.val, by omega⟩ : Fin (a + b)).castSucc) =
              (fun i : Fin a => f ⟨i.val, by omega⟩) := rfl
    have h2 : (fun j : Fin b => f (⟨a + j.val, by omega⟩ : Fin (a + b)).castSucc) =
              (fun j : Fin b => f ⟨a + j.val, by omega⟩) := rfl
    have h3 : f (Fin.last (a + b)) = f ⟨a + b, by omega⟩ := rfl
    rw [h1, h2, h3]; omega

private theorem finSumNat_mul3 {N : Nat} (f : Fin (3 * N) → Nat) :
    finSumNat f = finSumNat (fun r : Fin 3 => finSumNat (fun q : Fin N => f ⟨q.val * 3 + r.val, by omega⟩)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hsplit := finSumNat_append (a := 3 * N) (b := 3) (fun k : Fin (3 * N + 3) => f ⟨k.val, by omega⟩)
    have heqL := finSumNat_cast (show 3 * (N + 1) = 3 * N + 3 by omega) f
    rw [heqL, hsplit, ih (fun k => f ⟨k.val, by omega⟩), ← finSumNat_add]
    apply finSumNat_congr; intro r
    change finSumNat (fun q : Fin N => f ⟨q.val * 3 + r.val, by omega⟩) + f ⟨3 * N + r.val, by omega⟩ =
           finSumNat (fun q : Fin N => f ⟨q.val * 3 + r.val, by omega⟩) + f ⟨N * 3 + r.val, by omega⟩
    congr 2; apply Fin.ext; dsimp; omega

private theorem finSumNat_pow3_succ (n : Nat) (f : Fin (3 ^ (n + 1)) → Nat) :
    finSumNat f = finSumNat (fun r : Fin 3 =>
      finSumNat (fun q : Fin (3 ^ n) => f ⟨q.val * 3 + r.val, by
        have := q.isLt; have := r.isLt; rw [Nat.pow_succ]; omega⟩)) := by
  have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [finSumNat_cast h3 f, finSumNat_mul3]

private theorem degMono_le_2n : ∀ (n code : Nat), degMono n code ≤ 2 * n
  | 0, _ => Nat.le_refl 0
  | n + 1, code => by
      simp only [degMono]
      have h1 : code % 3 ≤ 2 := by omega
      have h2 := degMono_le_2n n (code / 3)
      omega

private theorem idxListOfPred_len_eq_finSumNat {m : Nat} (P : Fin m → Bool) :
    (idxListOfPred P).length = finSumNat (fun i : Fin m => if P i then 1 else 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [idxListOfPred, finSumNat]
    rw [← ih (fun i => P i.castSucc)]
    cases P (Fin.last m) <;> simp

/-- Exact generating-function identity: `∑_{α < 3^n} p^{deg α} · q^{2n - deg α} = (q² + pq + p²)^n`! -/
private theorem chernoff_generating_sum (p q : Nat) : ∀ n : Nat,
    finSumNat (fun α : Fin (3 ^ n) => p ^ degMono n α.val * q ^ (2 * n - degMono n α.val)) =
    (q * q + p * q + p * p) ^ n
  | 0 => rfl
  | n + 1 => by
      rw [finSumNat_pow3_succ n]
      have h3 : ∀ g : Fin 3 → Nat, finSumNat g = g 0 + g 1 + g 2 := fun g => by
        simp [finSumNat]
      rw [h3]
      have hbranch : ∀ (r : Fin 3),
          finSumNat (fun α : Fin (3 ^ n) =>
            p ^ degMono (n + 1) (α.val * 3 + r.val) *
            q ^ (2 * (n + 1) - degMono (n + 1) (α.val * 3 + r.val))) =
          (p ^ r.val * q ^ (2 - r.val)) * (q * q + p * q + p * p) ^ n := by
        intro r
        rw [← chernoff_generating_sum p q n, ← finSumNat_mul_left]
        apply finSumNat_congr; intro α
        have hdiv : (α.val * 3 + r.val) / 3 = α.val := by have := r.isLt; omega
        have hmod : (α.val * 3 + r.val) % 3 = r.val := by have := r.isLt; omega
        have hdle := degMono_le_2n n α.val
        have hrle : r.val ≤ 2 := by have := r.isLt; omega
        simp only [degMono, hdiv, hmod]
        rw [show 2 * (n + 1) - (r.val + degMono n α.val) = (2 - r.val) + (2 * n - degMono n α.val) by omega,
            Nat.pow_add, Nat.pow_add]
        ac_rfl
      rw [hbranch 0, hbranch 1, hbranch 2]
      have h0 : p ^ (0 : Fin 3).val * q ^ (2 - (0 : Fin 3).val) = q * q := by
        simp [Nat.pow_succ]
      have h1 : p ^ (1 : Fin 3).val * q ^ (2 - (1 : Fin 3).val) = p * q := by
        simp [Nat.pow_succ]
      have h2 : p ^ (2 : Fin 3).val * q ^ (2 - (2 : Fin 3).val) = p * p := by
        simp [Nat.pow_succ]
      rw [h0, h1, h2, Nat.pow_succ, Nat.mul_comm _ (q * q + p * q + p * p), ← Nat.add_mul, ← Nat.add_mul]

/-- **EXACT PURE-`Nat` CHERNOFF MONOMIAL BOUND:**
    For EVERY `0 < p ≤ q` and EVERY `n ≥ 0`:
      `(monoCount n (2 * n / 3))³ · (p² · q⁴)^n ≤ (q² + p q + p²)^{3 n}`! -/
theorem monoCount_chernoff_cube {p q : Nat} (_hp : 0 < p) (hpq : p ≤ q) (n : Nat) :
    monoCount n (2 * n / 3) ^ 3 * (p * p * (q * q * (q * q))) ^ n ≤
    (q * q + p * q + p * p) ^ (3 * n) := by
  let d := 2 * n / 3
  have hd_le : d ≤ 2 * n := by omega
  have h1 : monoCount n d * (p ^ d * q ^ (2 * n - d)) ≤ (q * q + p * q + p * p) ^ n := by
    rw [← chernoff_generating_sum p q n]
    unfold monoCount monoList
    rw [idxListOfPred_len_eq_finSumNat, Nat.mul_comm, ← finSumNat_mul_left]
    apply finSumNat_le; intro α
    by_cases hle : degMono n α.val ≤ d
    · simp only [hle, decide_true, ↓reduceIte, Nat.mul_one]
      have hdiff : degMono n α.val + (d - degMono n α.val) = d := by omega
      have hdiff2 : (d - degMono n α.val) + (2 * n - d) = 2 * n - degMono n α.val := by omega
      calc p ^ d * q ^ (2 * n - d)
          = p ^ degMono n α.val * (p ^ (d - degMono n α.val) * q ^ (2 * n - d)) := by
              rw [← Nat.mul_assoc, ← Nat.pow_add, hdiff]
        _ ≤ p ^ degMono n α.val * (q ^ (d - degMono n α.val) * q ^ (2 * n - d)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpq _))
        _ = p ^ degMono n α.val * q ^ (2 * n - degMono n α.val) := by
              rw [← Nat.pow_add, hdiff2]
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]; exact Nat.zero_le _
  have hcube := Nat.pow_le_pow_left h1 3
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm n 3] at hcube
  -- Compare (p^2 * q^4)^n = p^(2n) * q^(4n) ≤ p^(3d) * q^(6n - 3d) because 3d ≤ 2n and p ≤ q!
  have h3d : 3 * d ≤ 2 * n := by omega
  have hcmp : (p * p * (q * q * (q * q))) ^ n ≤ p ^ (d * 3) * q ^ ((2 * n - d) * 3) := by
    have hL : (p * p * (q * q * (q * q))) ^ n = p ^ (2 * n) * q ^ (4 * n) := by
      have hp2 : p * p = p ^ 2 := by simp [Nat.pow_succ]
      have hq4 : q * q * (q * q) = q ^ 4 := by simp [Nat.pow_succ]; ac_rfl
      rw [hp2, hq4, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    rw [hL]
    have hgap1 : d * 3 + (2 * n - d * 3) = 2 * n := by omega
    have hgap2 : (2 * n - d * 3) + 4 * n = (2 * n - d) * 3 := by omega
    calc p ^ (2 * n) * q ^ (4 * n)
        = p ^ (d * 3) * (p ^ (2 * n - d * 3) * q ^ (4 * n)) := by
            rw [← Nat.mul_assoc, ← Nat.pow_add, hgap1]
      _ ≤ p ^ (d * 3) * (q ^ (2 * n - d * 3) * q ^ (4 * n)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpq _))
      _ = p ^ (d * 3) * q ^ ((2 * n - d) * 3) := by
            rw [← Nat.pow_add, hgap2]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hcmp) hcube

private theorem eg_chernoff_const_275510462 :
    (100000 * 100000 + 59307 * 100000 + 59307 * 59307) ^ 3 * 100000000 ^ 3 ≤
    59307 * 59307 * (100000 * 100000 * (100000 * 100000)) * 275510462 ^ 3 := by
  decide

private theorem eg_chernoff_const_27551047 :
    (59 * 59 + 35 * 59 + 35 * 35) ^ 3 * 10000000 ^ 3 ≤
    35 * 35 * (59 * 59 * (59 * 59)) * 27551047 ^ 3 := by
  decide

private theorem nat_le_of_cube_le {a b : Nat} (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hlt : b < a := by omega
    have hsq : b * b < a * a := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    have hcb : b * b * b < a * a * a := Nat.mul_lt_mul_of_lt_of_lt hsq hlt
    have hbe : b ^ 3 = b * b * b := by simp [Nat.pow_succ]
    have hae : a ^ 3 = a * a * a := by simp [Nat.pow_succ]
    omega

/-- **CROWN THEOREM 4A-1 — MONOMIAL EXPONENTIAL UPPER BOUND (`2.75510462^n` AND `2.7551047^n`):**
    Proves unconditionally for ALL `n ≥ 0`:
      `monoCount n (2 * n / 3) * 100000000 ^ n ≤ 275510462 ^ n`
    and `monoCount n (2 * n / 3) * 10000000 ^ n ≤ 27551047 ^ n`! -/
theorem monoCount_le_275510462 (n : Nat) :
    monoCount n (2 * n / 3) * 100000000 ^ n ≤ 275510462 ^ n ∧
    monoCount n (2 * n / 3) * 10000000 ^ n ≤ 27551047 ^ n := by
  constructor
  · apply nat_le_of_cube_le
    have hch := monoCount_chernoff_cube (p := 59307) (q := 100000) (by decide) (by decide) n
    have hbase := Nat.pow_le_pow_left eg_chernoff_const_275510462 n
    let D := (59307 * 59307 * (100000 * 100000 * (100000 * 100000))) ^ n
    have hD_pos : 0 < D := Nat.pow_pos (by decide)
    have hmul : (monoCount n (2 * n / 3) * 100000000 ^ n) ^ 3 * D ≤ (275510462 ^ n) ^ 3 * D := by
      have h1 : (monoCount n (2 * n / 3) * 100000000 ^ n) ^ 3 * D =
                (monoCount n (2 * n / 3) ^ 3 * D) * (100000000 ^ 3) ^ n := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm n 3]; ac_rfl
      have h2 : (275510462 ^ n) ^ 3 * D =
                (59307 * 59307 * (100000 * 100000 * (100000 * 100000)) * 275510462 ^ 3) ^ n := by
        dsimp only [D]
        rw [← Nat.pow_mul, Nat.mul_comm n 3, Nat.pow_mul, Nat.mul_comm ((275510462 ^ 3) ^ n), ← Nat.mul_pow]
      have h3 : (100000 * 100000 + 59307 * 100000 + 59307 * 59307) ^ (3 * n) * (100000000 ^ 3) ^ n =
                ((100000 * 100000 + 59307 * 100000 + 59307 * 59307) ^ 3 * 100000000 ^ 3) ^ n := by
        rw [Nat.pow_mul, ← Nat.mul_pow]
      rw [h1, h2]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hch) (by rw [h3]; exact hbase)
    exact Nat.le_of_mul_le_mul_right hmul hD_pos
  · apply nat_le_of_cube_le
    have hch := monoCount_chernoff_cube (p := 35) (q := 59) (by decide) (by decide) n
    have hbase := Nat.pow_le_pow_left eg_chernoff_const_27551047 n
    let D := (35 * 35 * (59 * 59 * (59 * 59))) ^ n
    have hD_pos : 0 < D := Nat.pow_pos (by decide)
    have hmul : (monoCount n (2 * n / 3) * 10000000 ^ n) ^ 3 * D ≤ (27551047 ^ n) ^ 3 * D := by
      have h1 : (monoCount n (2 * n / 3) * 10000000 ^ n) ^ 3 * D =
                (monoCount n (2 * n / 3) ^ 3 * D) * (10000000 ^ 3) ^ n := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm n 3]; ac_rfl
      have h2 : (27551047 ^ n) ^ 3 * D =
                (35 * 35 * (59 * 59 * (59 * 59)) * 27551047 ^ 3) ^ n := by
        dsimp only [D]
        rw [← Nat.pow_mul, Nat.mul_comm n 3, Nat.pow_mul, Nat.mul_comm ((27551047 ^ 3) ^ n), ← Nat.mul_pow]
      have h3 : (59 * 59 + 35 * 59 + 35 * 35) ^ (3 * n) * (10000000 ^ 3) ^ n =
                ((59 * 59 + 35 * 59 + 35 * 35) ^ 3 * 10000000 ^ 3) ^ n := by
        rw [Nat.pow_mul, ← Nat.mul_pow]
      rw [h1, h2]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hch) (by rw [h3]; exact hbase)
    exact Nat.le_of_mul_le_mul_right hmul hD_pos

/-- **CROWN THEOREM 4A-2 — TRICOLORED SUM-FREE UPPER BOUND (`≤ 3 · (2.75510462)^n`):**
    End-to-end zero-Mathlib proof for EVERY `n ≥ 0` and EVERY tricolored sum-free family
    `(X, Y, Z)` of size `m` in `𝔽₃ⁿ`:
      `m * 100000000 ^ n ≤ 3 * 275510462 ^ n` (strictly beating Tao `4a.md` `2.756` and `2.755105`!). -/
theorem tricolored_sumfree_eg_275510462 {n m : Nat}
    (X Y Z : Fin m → Fin n → Fin 3)
    (htri : ∀ a b c : Fin m, (∀ i : Fin n, X a i + Y b i + Z c i = 0) ↔ a = b ∧ b = c) :
    m * 100000000 ^ n ≤ 3 * 275510462 ^ n ∧
    m * 10000000 ^ n ≤ 3 * 27551047 ^ n := by
  have hle := tricolored_sumfree_le_3_monoCount X Y Z htri
  have hmc := monoCount_le_275510462 n
  refine ⟨?_, ?_⟩
  · calc m * 100000000 ^ n ≤ (3 * monoCount n (2 * n / 3)) * 100000000 ^ n :=
          Nat.mul_le_mul_right _ hle
      _ = 3 * (monoCount n (2 * n / 3) * 100000000 ^ n) := Nat.mul_assoc ..
      _ ≤ 3 * 275510462 ^ n := Nat.mul_le_mul_left 3 hmc.1
  · calc m * 10000000 ^ n ≤ (3 * monoCount n (2 * n / 3)) * 10000000 ^ n :=
          Nat.mul_le_mul_right _ hle
      _ = 3 * (monoCount n (2 * n / 3) * 10000000 ^ n) := Nat.mul_assoc ..
      _ ≤ 3 * 27551047 ^ n := Nat.mul_le_mul_left 3 hmc.2

/-- A subset `A : Fin m → Fin n → Fin 3` (injective embedding of `m` points) is a **cap set**
    in `𝔽₃ⁿ` if it contains no nontrivial 3-term arithmetic progression `x + z = 2 y` (equivalently
    `x + y + z = 0` in `𝔽₃ⁿ` only when `x = y = z`). -/
def IsCapSetF3 {n m : Nat} (A : Fin m → Fin n → Fin 3) : Prop :=
  (∀ a b : Fin m, (∀ i : Fin n, A a i = A b i) → a = b) ∧
  (∀ a b c : Fin m, (∀ i : Fin n, A a i + A c i = A b i + A b i) → a = b ∧ b = c)

/-- **CROWN THEOREM 4A-3 — ZERO-MATHLIB END-TO-END ELLENBERG–GIJSWIJT CAP-SET BOUND (`r₃(𝔽₃ⁿ) ≤ 3 · (2.75510462)^n`):**
    For EVERY dimension `n ≥ 0` and EVERY cap set `A` of size `m` in `𝔽₃ⁿ`:
      `m * 100000000 ^ n ≤ 3 * 275510462 ^ n`   (strictly beating both `2.756` and `2.755105`!). -/
theorem capset_f3_eg_275510462 {n m : Nat} (A : Fin m → Fin n → Fin 3) (hcap : IsCapSetF3 A) :
    m * 100000000 ^ n ≤ 3 * 275510462 ^ n ∧
    m * 10000000 ^ n ≤ 3 * 27551047 ^ n ∧
    m * 1000 ^ n ≤ 3 * 2756 ^ n := by
  have htri : ∀ a b c : Fin m, (∀ i : Fin n, A a i + A b i + A c i = 0) ↔ a = b ∧ b = c := by
    intro a b c
    constructor
    · intro hsum
      exact hcap.2 a b c (fun i => (f3_add_add_zero_iff (A a i) (A b i) (A c i)).mp (hsum i))
    · rintro ⟨rfl, rfl⟩ i
      generalize A a i = x; revert x; decide
  have hmain := tricolored_sumfree_eg_275510462 A A A htri
  refine ⟨hmain.1, hmain.2, ?_⟩
  have h1000 : 275510462 ^ n ≤ (2756 * 100000) ^ n :=
    Nat.pow_le_pow_left (by decide : 275510462 ≤ 2756 * 100000) n
  have hpow : (100000000 : Nat) ^ n = 1000 ^ n * 100000 ^ n := by
    rw [← Nat.mul_pow]
  have hmul : (m * 1000 ^ n) * 100000 ^ n ≤ (3 * 2756 ^ n) * 100000 ^ n := by
    calc (m * 1000 ^ n) * 100000 ^ n
        = m * 100000000 ^ n := by rw [hpow, Nat.mul_assoc]
      _ ≤ 3 * 275510462 ^ n := hmain.1
      _ ≤ 3 * (2756 * 100000) ^ n := Nat.mul_le_mul_left 3 h1000
      _ = (3 * 2756 ^ n) * 100000 ^ n := by rw [Nat.mul_pow, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))

end FrontierCrowns.EllenbergGijswijt
