/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Palomar Solution Verification (`Solution.lean`):
Discharges every single target in `Challenge.lean` with zero `sorry`, zero `admit`,
zero `native_decide`, zero Mathlib, and strictly standard Lean axioms.
-/

import FrontierCrowns

namespace FrontierCrowns.Challenge

open FrontierCrowns.DFlow
open FrontierCrowns.ShannonAllOdd
open FrontierCrowns.FourCBarriers
open FrontierCrowns.PaleyCertCore
open FrontierCrowns.EllenbergGijswijt
open FrontierCrowns.FourBPrimePower
open FrontierCrowns.PaleyP733
open FrontierCrowns.PaleyP757
open FrontierCrowns.PaleyP761
open FrontierCrowns.PaleyP769
open FrontierCrowns.PaleyP773
open FrontierCrowns.TripleCrown4a4bPaley66
open FrontierCrowns.RankinTier11

theorem target_pillar1_dflow_all_k_crowns :
    (∀ (p D : Nat), FrontierCrowns.IsPrimeNat p → (hp3 : 3 ≤ p) → 1 ≤ D → D < p →
      (∀ (P : Nat) (hP : 0 < P) (w : Fin P → Bool),
        IsDSafePeriodic p D P hP w → p * weightFin P w ≤ (p - 1) * P) ∧
      (∃ w : Fin p → Bool, IsDSafePeriodic p D p (by omega) w ∧ weightFin p w = p - 1)) ∧
    ((∀ D : Nat, 4 ≤ D → ∀ (P : Nat) (hP : 0 < P) (w : Fin P → Bool),
        IsDSafePeriodic 3 D P hP w → 9 * weightFin P w ≤ 4 * P) ∧
     (∃ w : Fin 9 → Bool, IsDSafePeriodic 3 8 9 (by decide) w ∧ weightFin 9 w = 4)) ∧
    ((∀ D : Nat, 2 ≤ D → ∀ (P : Nat) (hP : 0 < P) (w : Fin P → Bool),
        IsDSafePeriodic 4 D P hP w → 3 * weightFin P w ≤ 2 * P) ∧
     (∃ w : Fin 12 → Bool, IsDSafePeriodic 4 3 12 (by decide) w ∧ weightFin 12 w = 8)) :=
  ⟨fun _p _D hp hp3 hD1 hDp => dflow_all_prime_plateau_exact hp hp3 hD1 hDp,
   dflow_exact_beta3_d4_to_d8,
   ⟨dflow_exact_beta4_d1_to_d3.2.2.1, dflow_exact_beta4_d1_to_d3.2.2.2⟩⟩

theorem target_pillar2_shannon_all_odd_cycles :
    (∀ m : Nat, 8 ≤ m →
      ∃ B : Nat, HasCycleStrongPowIndep (2 * m + 1) 8 B ∧ (m * m + m / 2) ^ 4 < B) ∧
    (∀ q : Nat, 4 ≤ q → 4 * q + 3 ≤ 135 →
      HasCycleStrongPowIndep (4 * q + 3) 8 (shannon3Mod4_O1_lb q)) :=
  ⟨all_odd_cycles_ge17_d8_shannon_beats_hales,
   fun q hq _ => shannon3Mod4_O1_indep q hq⟩

theorem target_pillar3_fourc_barriers_and_escapes :
    ((∀ A B : Fin 5 → Bool, Is3APFreeZ5 A → Is3APFreeZ5 B →
        finSumNat 5 (fun x => finSumNat 5 (fun y => if A x && B y then 1 else 0)) ≤ 4) ∧
     (Is3APFreeZ5Sq z5SqCap6 ∧
        finSumNat 5 (fun x => finSumNat 5 (fun y => if z5SqCap6 x y then 1 else 0)) = 6)) ∧
    ((∀ A B : Fin 3 → Fin 3 → Bool, IsCapF3Sq A → IsCapF3Sq B →
        finSumNat 3 (fun x1 => finSumNat 3 (fun y1 =>
          finSumNat 3 (fun x2 => finSumNat 3 (fun y2 => if A x1 y1 && B x2 y2 then 1 else 0)))) ≤ 16) ∧
     (IsCapF3Four ellipticQuadricCap20 ∧ weightFin 81 ellipticQuadricCap20 = 20)) :=
  ⟨nonadditive_cap_escape_z5_sq, nonadditive_cap_escape_f3_4⟩

theorem target_pillar4a_eg_275510462 {n m : Nat} (A : Fin m → Fin n → Fin 3) (hcap : IsCapSetF3 A) :
    m * 100000000 ^ n ≤ 3 * 275510462 ^ n ∧
    m * 10000000 ^ n ≤ 3 * 27551047 ^ n ∧
    m * 1000 ^ n ≤ 3 * 2756 ^ n :=
  capset_f3_eg_275510462 A hcap

theorem target_pillar4b_prime_square_all_odd {p g : Nat} (hp : FrontierCrowns.IsPrimeNat p)
    (hodd : p % 2 = 1) (hg : IsQNR p g) {η : Fp2} (hη : IsFp2NonSq p g η) :
    let Fsub : List Fp2 := (List.range p).map (fun a => (a, 0))
    ((IsPaleyFp2Clique p g Fsub ∧ Fsub.length = p) ∧
     (∀ C : List Fp2, IsPaleyFp2Clique p g C → C.length ≤ p)) ∧
    ((IsPaleyFp2Indep p g (Fsub.map (fp2Mul p g η)) ∧ (Fsub.map (fp2Mul p g η)).length = p) ∧
     (∀ I : List Fp2, IsPaleyFp2Indep p g I → I.length ≤ p)) :=
  paley_prime_square_exact_all_odd_primes hp hodd hg hη

theorem target_pillar4c_paley_66_closure :
    (((IsPaleyClique 733 wit733 ∧ wit733.length = 11) ∧ (∀ K : List Nat, IsPaleyClique 733 K → K.length ≤ 11)) ∧
     ((∃ W : List Nat, IsSqDiffFree 733 W ∧ W.length = 11) ∧ (∀ A : List Nat, IsSqDiffFree 733 A → A.length ≤ 11))) ∧
    (((IsPaleyClique 757 wit757 ∧ wit757.length = 11) ∧ (∀ K : List Nat, IsPaleyClique 757 K → K.length ≤ 11)) ∧
     ((∃ W : List Nat, IsSqDiffFree 757 W ∧ W.length = 11) ∧ (∀ A : List Nat, IsSqDiffFree 757 A → A.length ≤ 11))) ∧
    (((IsPaleyClique 761 wit761 ∧ wit761.length = 11) ∧ (∀ K : List Nat, IsPaleyClique 761 K → K.length ≤ 11)) ∧
     ((∃ W : List Nat, IsSqDiffFree 761 W ∧ W.length = 11) ∧ (∀ A : List Nat, IsSqDiffFree 761 A → A.length ≤ 11))) ∧
    (((IsPaleyClique 769 wit769 ∧ wit769.length = 11) ∧ (∀ K : List Nat, IsPaleyClique 769 K → K.length ≤ 11)) ∧
     ((∃ W : List Nat, IsSqDiffFree 769 W ∧ W.length = 11) ∧ (∀ A : List Nat, IsSqDiffFree 769 A → A.length ≤ 11))) ∧
    (((IsPaleyClique 773 wit773 ∧ wit773.length = 11) ∧ (∀ K : List Nat, IsPaleyClique 773 K → K.length ≤ 11)) ∧
     ((∃ W : List Nat, IsSqDiffFree 773 W ∧ W.length = 11) ∧ (∀ A : List Nat, IsSqDiffFree 773 A → A.length ≤ 11))) :=
  ⟨paley_p733_exact, paley_p757_exact, paley_p761_exact, paley_p769_exact, paley_p773_exact⟩

theorem target_pillar5_tier11_and_erdos142_exclusion :
    ((∀ k : Nat, 1025 ≤ k → k ≤ 2048 →
        tier11Pow11Num k * 1000 ^ 11 < (tier11CeilingMilli k) ^ 11 * prod5Den ∧
        tier11CeilingMilli k * 10000 < 352000 * 6666) ∧
     (tier11Pow11Num 2048 * 1000 ^ 11 < 220286 ^ 11 * prod5Den ∧
      220286 * 10000 < 330503 * 6666)) ∧
    (∀ k a b C : Nat, 3 ≤ k → 0 < a → a < b → 1 ≤ C →
      ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
        ∃ A : List Nat, A.Nodup ∧ (∀ x ∈ A, x < N) ∧ IsKAPFreeList k A ∧ C ^ b * N ^ a < A.length ^ b) :=
  ⟨⟨tier11_all_1024_lengths_beat_rankin_and_obryant.1,
    tier11_all_1024_lengths_beat_rankin_and_obryant.2.1⟩,
   fun k a b C hk ha hab hC => erdos142_unconditional_sublinear_power_law_exclusion k a b C hk ha hab hC⟩

end FrontierCrowns.Challenge
