/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Axiom Audit File (`VerifyAxioms.lean`):
Audits `#print axioms` on every headline theorem across all five pillars, confirming
every theorem depends strictly on standard Lean axioms (`⊆ [propext, Classical.choice, Quot.sound]`,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).
-/

import FrontierCrowns

-- Pillar 1: Universal All-k D-Flow & Direction Transfer
#print axioms FrontierCrowns.DFlow.dflow_all_k_exact_sandwich
#print axioms FrontierCrowns.DFlow.dflow_all_k_potential_dual
#print axioms FrontierCrowns.DFlow.dflow_all_k_d1_exact
#print axioms FrontierCrowns.DFlow.dflow_all_prime_plateau_exact
#print axioms FrontierCrowns.DFlow.dflow_exact_beta3_d3
#print axioms FrontierCrowns.DFlow.dflow_exact_beta3_d4_to_d8
#print axioms FrontierCrowns.DFlow.dflow_exact_beta4_d1_to_d3
#print axioms FrontierCrowns.DFlow.dflow_all_k_orbit_direction_gate
#print axioms FrontierCrowns.DFlow.dflow_all_k_alteration_gate
#print axioms FrontierCrowns.DFlow.dflow_all_k_dyadic_erdos3_bridge
#print axioms FrontierCrowns.DFlow.dflow_beta5_d4_exact
#print axioms FrontierCrowns.DFlow.dflow_adversarial_word8_not_d4_safe

-- Pillar 2: Shifted Baumert Contraction & All-Odd-Cycle Shannon Capacity (N >= 17)
#print axioms FrontierCrowns.ShannonAllOdd.shifted_baumert_strong_product_lift_indep
#print axioms FrontierCrowns.ShannonAllOdd.shifted_pair_block_weight_exact
#print axioms FrontierCrowns.ShannonAllOdd.gcd_hit_count_exact
#print axioms FrontierCrowns.ShannonAllOdd.all_1mod4_d8_shannon_beats_hales
#print axioms FrontierCrowns.ShannonAllOdd.all_3mod4_d8_shannon_beats_hales
#print axioms FrontierCrowns.ShannonAllOdd.all_odd_cycles_ge17_d8_shannon_beats_hales
#print axioms FrontierCrowns.ShannonAllOdd.shannon_3mod4_ahmed_sweep_14_of_14
#print axioms FrontierCrowns.ShannonAllOdd.shannon_3mod4_new_records_c87_to_c135
#print axioms FrontierCrowns.ShannonAllOdd.shannon_boundary_and_adversarial

-- Pillar 3: 4c Architecture Barriers, Non-Additive Cap Escapes & Perron Carry Lower Bounds
#print axioms FrontierCrowns.FourCBarriers.f2_linear_fiber_card_exact
#print axioms FrontierCrowns.FourCBarriers.matrix_half_rank_fiber_collision
#print axioms FrontierCrowns.FourCBarriers.rank1_two_branch_coarea_barrier
#print axioms FrontierCrowns.FourCBarriers.signed_quadratic_two_copy_domination
#print axioms FrontierCrowns.FourCBarriers.nonadditive_cap_escape_z5_sq
#print axioms FrontierCrowns.FourCBarriers.nonadditive_cap_escape_f3_4
#print axioms FrontierCrowns.FourCBarriers.collatz_wielandt_subeigen_power_lb
#print axioms FrontierCrowns.FourCBarriers.certified_carry_coupled_and_behrend_gap

-- Pillar 4: Zero-Mathlib Ellenberg-Gijswijt 2.75510462, Universal F_{p^2} Paley Closure & 66-Prime Chain
#print axioms FrontierCrowns.EllenbergGijswijt.f3_rank_nullity
#print axioms FrontierCrowns.EllenbergGijswijt.f3_diagonal_slice_rank_ge
#print axioms FrontierCrowns.EllenbergGijswijt.tricolored_sumfree_eg_275510462
#print axioms FrontierCrowns.EllenbergGijswijt.capset_f3_eg_275510462
#print axioms FrontierCrowns.FourBPrimePower.paley_prime_square_exact_all_odd_primes
#print axioms FrontierCrowns.FourBPrimePower.fourb_q215_cleared_integer_wall_audit
#print axioms FrontierCrowns.TripleCrown4a4bPaley66.crown_4a_eg_275510462
#print axioms FrontierCrowns.TripleCrown4a4bPaley66.crown_4b_prime_square_and_q215_wall
#print axioms FrontierCrowns.TripleCrown4a4bPaley66.paley_66_consecutive_closure_733_to_773

-- Pillar 5: World-First Tier-11 Rankin Sweep (k=3..2048), D=512 Half-Space, Behrend & Erdos #142 Boundary
#print axioms FrontierCrowns.RankinTier11.stage1_to_5_log2_certs
#print axioms FrontierCrowns.RankinTier11.tier11_classical_exact_identities
#print axioms FrontierCrowns.RankinTier11.tier11_all_1024_lengths_beat_rankin_and_obryant
#print axioms FrontierCrowns.RankinTier11.tier11_d512_separating_halfspace
#print axioms FrontierCrowns.RankinTier11.rankin_stage_exponent_fixed_point
#print axioms FrontierCrowns.RankinTier11.behrend_sphere_3ap_free
#print axioms FrontierCrowns.RankinTier11.erdos142_unconditional_sublinear_power_law_exclusion
#print axioms FrontierCrowns.RankinTier11.behrend_strictly_below_every_polylog
#print axioms FrontierCrowns.RankinTier11.erdos142_REDUCTION_ONLY_dyadic_reciprocal_convergence
