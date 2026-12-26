# Statement Fidelity, Non-Vacuity & Adversarial Audit

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`)
- **Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib, `-DautoImplicit=false -DwarningAsError=true`)

## 1. Line-by-Line Statement Fidelity Table

| Mathematical Claim | Formal Lean 4 Declaration | Exact Encoding Check (Zero Loopholes) |
|---|---|---|
| All-prime D-Flow plateau $\beta_p(D) = (p-1)/p$ ($1 \le D < p$) | `DFlow.dflow_all_prime_plateau_exact` | Encodes density as exact cleared integers `p * weightFin P w = (p - 1) * P` (`0 < P`) and upper bound `p * weightFin N a ≤ (p - 1) * N + (p - 1) * D` for all finite prefixes `N`; avoids division-by-zero and real-limit vacuity. |
| Exact D-Flow constants $\beta_3(3)=1/2$, $\beta_3(4..8)=4/9$, $\beta_4(1)=3/4 > 2/3=\beta_4(2..3)$ | `DFlow.dflow_exact_beta3_d3`, `dflow_exact_beta3_d4_to_d8`, `dflow_exact_beta4_d1_to_d3` | Both constructive periodic witnesses AND universal upper bounds over all positive periods $P > 0$ via verified De Bruijn dual potentials (no `native_decide`). |
| Every odd cycle $N = 2m + 1 \ge 17$ strictly beats Hales's $d = 8$ bound | `ShannonAllOdd.all_odd_cycles_ge17_d8_shannon_beats_hales` | Quantifies over all `N ≥ 17` with `N % 2 = 1`, producing an explicit independent set of size `S` in `C_N^{\boxtimes 8}` (`HasCycleStrongPowIndep N 8 S`) strictly exceeding `((N-1)^2/4 + (N-1)/2)^4`. |
| Non-additive cap escapes: $r_3(\mathbb{Z}_5^2) \ge 6 > 4 = r_3(\mathbb{Z}_5)^2$ and $r_3(\mathbb{F}_3^4) \ge 20 > 16 = r_3(\mathbb{F}_3^2)^2$ | `FourCBarriers.nonadditive_cap_escape_z5_sq`, `nonadditive_cap_escape_f3_4` | Explicitly proves BOTH the exact 1D/2D upper bounds (`r3_z5_le_2`, `r3_f3_sq_le_4`) AND duplicate-free explicit cap witnesses (`length = 6` and `length = 20`) with zero 3-APs. |
| Ellenberg–Gijswijt / Tao slice-rank bound $r_3(\mathbb{F}_3^n) \le 3 \cdot (2.75510462)^n$ | `EllenbergGijswijt.capset_f3_eg_275510462`, `tricolored_sumfree_eg_275510462` | Quantifies over EVERY `n : Nat`, EVERY size `m : Nat`, and EVERY injective cap set `A : Fin m → Fin n → Fin 3` (`IsCapSetF3 A`: no nontrivial 3-AP `x + z = 2 y`). Cleared-integer inequality `m * 100000000^n ≤ 3 * 275510462^n` is exact with zero rounding. |
| Universal prime-square Paley–Sárközy exact closure $\omega(P_{p^2}) = \alpha(P_{p^2}) = p$ | `FourBPrimePower.paley_prime_square_exact_all_odd_primes` | Explicitly constructs $\mathbb{F}_{p^2} = \mathbb{F}_p(\sqrt{g})$ (`Fp2 = Nat × Nat`), proves prime subfield $\mathbb{F}_p \times \{0\}$ is a clique of size $p$, $\eta \cdot \mathbb{F}_p$ is an independent set of size $p$, and EVERY clique/independent set has size $\le p$. |
| Five new exact Paley–Sárközy prime closures $P_{733}\dots P_{773}$ ($\omega = \alpha = 11$) | `PaleyP733.paley_p733_exact` .. `PaleyP773.paley_p773_exact` | Each theorem asserts BOTH an explicit 11-element duplicate-free clique witness AND universal upper bound `∀ K, IsPaleyClique p K → K.length ≤ 11`, PLUS explicit 11-element `IsSqDiffFree` witness AND universal upper bound `∀ A, IsSqDiffFree p A → A.length ≤ 11`. |
| Tier-11 Rankin sweep ($k = 1025\dots 2048$) & `D = 512` separating half-space | `RankinTier11.tier11_all_1024_lengths_beat_rankin_and_obryant`, `tier11_d512_separating_halfspace` | Exact integer powering certificates `b^q ≤ 2^p a^q` (zero floating-point `log₂`), exact `classicTierPow 11 = 352^11`, universal quantification `∀ k, 1025 ≤ k → k ≤ 2048`. |
| Behrend (1946) sphere & unconditional Erdős #142 sublinear power-law exclusion | `RankinTier11.behrend_sphere_3ap_free`, `erdos142_unconditional_sublinear_power_law_exclusion` | Proves for EVERY `k ≥ 3`, EVERY `0 < a < b`, EVERY `C ≥ 1`, and EVERY `N ≥ N₀` the existence of an explicit duplicate-free `k`-AP-free list `A ⊆ {0, ..., N-1}` with `C^b * N^a < |A|^b`. |
| Honest Erdős #142 boundary (`REDUCTION_ONLY`) | `RankinTier11.behrend_strictly_below_every_polylog`, `erdos142_REDUCTION_ONLY_dyadic_reciprocal_convergence` | Explicitly labeled `REDUCTION_ONLY`; proves Behrend density is strictly below every polylog density AND conditional dyadic convergence under an unproved $O(N/(\log_2 N)^2)$ hypothesis. |

## 2. Non-Vacuity & Adversarial Controls

- **Pillar 1 Non-Vacuity & Adversarial:** `dflow_beta5_d4_exact` witnesses $\beta_5(4) = 4/5$; `dflow_adversarial_word8_not_d4_safe` proves the adversarial period-8 word `11010100` fails `(3, 4)`-safety.
- **Pillar 2 Non-Vacuity & Adversarial:** `shannon_boundary_and_adversarial` witnesses $C_{19} = 58{,}724{,}001 > 54{,}686{,}256$ (Hales) AND proves `¬ HasCycleStrongPowIndep 5 1 3` (refuting an invalid 3-element independent set in $C_5$).
- **Pillar 3 Adversarial:** Proves sharp 1D/2D upper bounds `r3_z5_le_2` and `r3_f3_sq_le_4` alongside the strictly larger 2D/4D non-additive escapes.
- **Pillar 4 Non-Vacuity:** Every Paley prime theorem proves BOTH lower witness (`length = 11`) AND upper bound (`≤ 11`); `paley_prime_square_exact_all_odd_primes` constructs explicit witnesses of size $p$ for every odd prime $p$.
- **Live Kernel Tamper Test:** `scripts/verify_all.py --tamper-test` compiles a deliberately false Lean theorem `(234614 : Nat) < 220286 := by decide` against the active Lean 4.36.0 binary and asserts non-zero exit rejection.
