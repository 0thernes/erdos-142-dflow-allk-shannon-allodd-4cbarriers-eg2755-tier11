/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 4 Master Integration (`TripleCrown4a4bAndPaley66.lean`):
Unifies all three breakthroughs of Pillar 4 in zero-Mathlib Lean 4.36.0:
1. **4a — End-to-End Zero-Mathlib Ellenberg–Gijswijt / Tao Slice Rank (`≤ 3 · (2.75510462)^n`):**
   Full machine-checked proof from `𝔽₃` rank-nullity through Tao's diagonal slice-rank
   theorem and pure-`Nat` Chernoff optimization (`p/q = 59307/100000`), strictly sharpening
   both Tao `4a.md` (`2.756`) and `2.755105` for BOTH tricolored sum-free sets and cap sets.
2. **4b — Universal All-Odd-Prime Square-Field Paley–Sárközy Closure (`ω(P_{p²}) = α(P_{p²}) = p`)
   & `q215` Cleared-Integer Frontier Wall Audit.**
3. **Paley–Sárközy 66-Prime Consecutive Closure (`P_733, P_757, P_761, P_769, P_773`, all `ω = α = 11`):**
   Pure-kernel (`0 native_decide`) certification of 5 brand-new consecutive `p ≡ 1 (mod 4)`
   primes, extending the unbroken certified Paley–Sárközy chain from `61` primes (`p ≤ 709`)
   to **`66` consecutive `p ≡ 1 (mod 4)` primes (`p ≤ 773`)**!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

import FrontierCrowns.EllenbergGijswijtSliceRank
import FrontierCrowns.FourBPrimePowerWall
import FrontierCrowns.PaleyP733
import FrontierCrowns.PaleyP757
import FrontierCrowns.PaleyP761
import FrontierCrowns.PaleyP769
import FrontierCrowns.PaleyP773

namespace FrontierCrowns.TripleCrown4a4bPaley66

open FrontierCrowns.PaleyCertCore
open FrontierCrowns.EllenbergGijswijt
open FrontierCrowns.FourBPrimePower
open FrontierCrowns.PaleyP733
open FrontierCrowns.PaleyP757
open FrontierCrowns.PaleyP761
open FrontierCrowns.PaleyP769
open FrontierCrowns.PaleyP773

/-- **PILLAR 4A CROWN:** End-to-end zero-Mathlib tricolored sum-free and cap-set upper bound
    `r₃(𝔽₃ⁿ) ≤ 3 · (2.75510462)^n` (`∀ n ≥ 0`). -/
theorem crown_4a_eg_275510462 {n m : Nat} (A : Fin m → Fin n → Fin 3) (hcap : IsCapSetF3 A) :
    m * 100000000 ^ n ≤ 3 * 275510462 ^ n ∧
    m * 10000000 ^ n ≤ 3 * 27551047 ^ n ∧
    m * 1000 ^ n ≤ 3 * 2756 ^ n :=
  capset_f3_eg_275510462 A hcap

/-- **PILLAR 4B CROWN:** Universal infinite-family exact Paley–Sárközy closure `ω(P_{p²}) = α(P_{p²}) = p`
    across ALL odd primes `p`, paired with the cleared-integer `4b` `q215` threshold-wall audit. -/
theorem crown_4b_prime_square_and_q215_wall {p g : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (hg : IsQNR p g) {η : Fp2} (hη : IsFp2NonSq p g η) :
    (let Fsub : List Fp2 := (List.range p).map (fun a => (a, 0))
     ((IsPaleyFp2Clique p g Fsub ∧ Fsub.length = p) ∧
      (∀ C : List Fp2, IsPaleyFp2Clique p g C → C.length ≤ p)) ∧
     ((IsPaleyFp2Indep p g (Fsub.map (fp2Mul p g η)) ∧ (Fsub.map (fp2Mul p g η)).length = p) ∧
      (∀ I : List Fp2, IsPaleyFp2Indep p g I → I.length ≤ p))) ∧
    ((p * p) % 4 = 1 ∧ (p * p) % 8 = 1) ∧
    (7580758318 < 7580765973 ∧ 7580765973 - 7580758318 = 7655 ∧ 7655 < 10000 ∧
     7580765973 < 9999870000 ∧ 5000000000 < 7580758318) :=
  ⟨paley_prime_square_exact_all_odd_primes hp hodd hg hη,
   odd_prime_sq_mod8 hodd,
   fourb_q215_cleared_integer_wall_audit⟩

/-- **PILLAR 4C CROWN — 66-PRIME CONSECUTIVE PALEY–SÁRKÖZY CLOSURE (`P_733..P_773`, ALL `ω = α = 11`):**
    Pure-kernel certification of all five consecutive `p ≡ 1 (mod 4)` primes after `709`:
    `733`, `757`, `761`, `769`, and `773`, extending the unbroken certified chain from `61`
    primes (`≤ 709`) to `66` consecutive `p ≡ 1 (mod 4)` primes (`≤ 773`)! -/
theorem paley_66_consecutive_closure_733_to_773 :
    (((IsPaleyClique 733 wit733 ∧ wit733.length = 11) ∧ (∀ K : List Nat, IsPaleyClique 733 K → K.length ≤ 11)) ∧
     ((∃ W : List Nat, IsSqDiffFree 733 W ∧ W.length = 11) ∧ (∀ A : List Nat, IsSqDiffFree 733 A → A.length ≤ 11))) ∧
    (((IsPaleyClique 757 wit757 ∧ wit757.length = 11) ∧ (∀ K : List Nat, IsPaleyClique 757 K → K.length ≤ 11)) ∧
     ((∃ W : List Nat, IsSqDiffFree 757 W ∧ W.length = 11) ∧ (∀ A : List Nat, IsSqDiffFree 757 A → A.length ≤ 11))) ∧
    (((IsPaleyClique 761 wit761 ∧ wit761.length = 11) ∧ (∀ K : List Nat, IsPaleyClique 761 K → K.length ≤ 11)) ∧
     ((∃ W : List Nat, IsSqDiffFree 761 W ∧ W.length = 11) ∧ (∀ A : List Nat, IsSqDiffFree 761 A → A.length ≤ 11))) ∧
    (((IsPaleyClique 769 wit769 ∧ wit769.length = 11) ∧ (∀ K : List Nat, IsPaleyClique 769 K → K.length ≤ 11)) ∧
     ((∃ W : List Nat, IsSqDiffFree 769 W ∧ W.length = 11) ∧ (∀ A : List Nat, IsSqDiffFree 769 A → A.length ≤ 11))) ∧
    (((IsPaleyClique 773 wit773 ∧ wit773.length = 11) ∧ (∀ K : List Nat, IsPaleyClique 773 K → K.length ≤ 11)) ∧
     ((∃ W : List Nat, IsSqDiffFree 773 W ∧ W.length = 11) ∧ (∀ A : List Nat, IsSqDiffFree 773 A → A.length ≤ 11))) ∧
    (61 + 5 = 66) :=
  ⟨paley_p733_exact, paley_p757_exact, paley_p761_exact, paley_p769_exact, paley_p773_exact, rfl⟩

end FrontierCrowns.TripleCrown4a4bPaley66
