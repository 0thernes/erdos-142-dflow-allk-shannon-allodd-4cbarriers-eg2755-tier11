# Zero-Mathlib Five-Pillar Frontier Suite for Erdős #142

**All-$k$ $D$-Flow · All-Odd-Cycle Shannon Capacity ($N \ge 17$) · $4c$ Architecture Barriers & Non-Additive Escapes · Ellenberg–Gijswijt $2.75510462$ · Universal $\mathbb{F}_{p^2}$ & 66-Prime Paley–Sárközy Chain · World-First Tier-11 Rankin Lower Bounds ($k \le 2048$)**

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`)
- **ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)
- **Web / GitHub:** [`https://0thernes.art`](https://0thernes.art) · [`https://github.com/0thernes`](https://github.com/0thernes)
- **Lean Toolchain:** Pinned `leanprover/lean4:v4.36.0` (zero Mathlib, zero external dependencies, `-DautoImplicit=false -DwarningAsError=true`)
- **Verification Status:** `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms across all proof modules; `47/47` headline theorems audited strictly within `[propext, Classical.choice, Quot.sound]` (`14` strictly choice-free, `2` zero-axiom `[]`), replayed independently by `lake env leanchecker --fresh FrontierCrowns` and `lake env leanchecker --fresh Solution`, and cross-checked by an AST-audited zero-float exact integer Python oracle (`scripts/verify_all.py --tamper-test`).
- **Preprint Status:** Preprint; not externally peer reviewed. `doi: null` (no fabricated DOI).

> **Honest Epistemic Boundary:** Nothing in this repository solves Erdős Problem #142 (\$10,000), determines the exact asymptotic constants $C_{4a}, C_{4b}, C_{4c}$, evaluates exact $\Theta(C_N)$ for any odd $N \ge 7$, or improves Rankin's asymptotic exponent $1/\lceil\log_2 k\rceil$. Every conditional bridge theorem is explicitly labeled `REDUCTION_ONLY` in both Lean (`erdos142_REDUCTION_ONLY_dyadic_reciprocal_convergence`) and `CLAIMS.md`.

---

## Five Machine-Checked Pillars

| Pillar | Lean Module(s) | Headline Machine-Checked Results |
| :--- | :--- | :--- |
| **1. Universal All-$k$ $D$-Flow** | `FrontierCrowns/DFlowAllKAndDirectionTransfer.lean` | Sharp $D$-zero periodic-to-interval sandwich, De Bruijn integer potential duality, exact all-$k$ $\beta_k(1)=(k-1)/k$, universal all-prime plateau $\beta_p(D)=(p-1)/p$ ($1\le D<p$), pure-kernel $\beta_3(3)=1/2$, $\beta_3(4..8)=4/9$, $\beta_4(1)=3/4 > 2/3=\beta_4(2..3)$, all-$k$ $\mathbb{F}_p^m$ orbit-direction & alteration gates, and Erdős #3 dyadic bridge. |
| **2. All-Odd-Cycle Shannon Capacity** | `FrontierCrowns/ShiftedBaumertShannonAllOdd.lean` | Universal shifted Baumert interleaved contraction $C_{n+2}\to C_n$, exact pair-block weight & $O(1)$ $\gcd$-hit formula, universal dominance over Hales ($d=8$) for **every** odd cycle $C_N$ ($N=2m+1\ge 17$), 14/14 strict improvements on $C_{31}\dots C_{83}$, and 13 new records $C_{87}\dots C_{135}$ reaching $\alpha(C_{135}^{\boxtimes 8}) \ge 424{,}400{,}205{,}554{,}375$. |
| **3. $4c$ Barriers & Non-Additive Escapes** | `FrontierCrowns/FourCArchitectureBarriersAndEscape.lean` | Exact $\mathbb{F}_2$ linear fiber cardinality & half-rank collision, rank-1 coarea & signed quadratic domination barriers, minimal non-additive cap escapes ($6 > 4$ in $\mathbb{Z}_5^2$ and $20 > 16$ in $\mathbb{F}_3^4$ against exhaustive product bounds $r_3(\mathbb{Z}_5)\le 2$ and $r_3(\mathbb{F}_3^2)\le 4$), and pure-integer Collatz–Wielandt Perron carry-coupled rate $\ge 2.618$. |
| **4A. Zero-Mathlib Ellenberg–Gijswijt** | `FrontierCrowns/EllenbergGijswijtSliceRank.lean` | First-principles zero-Mathlib $\mathbb{F}_3$ rank-nullity, maximal-support kernel, Tao diagonal slice-rank lower bound, base-3 monomial bucket expansion, and exact integer Chernoff bound proving $r_3(\mathbb{F}_3^n) \le 3\cdot(2.75510462)^n$ ($\forall n \ge 0$, strictly beating $2.756$ and $2.755105$). |
| **4B. Universal $\mathbb{F}_{p^2}$ Closure & $4b$ Wall** | `FrontierCrowns/FourBPrimePowerWall.lean` | Explicit $\mathbb{F}_{p^2}=\mathbb{F}_p(\sqrt{g})$ arithmetic proving $\omega(P_{p^2}) = \alpha(P_{p^2}) = p$ for **every** odd prime $p$, plus exact cleared-integer $4b$ `q215` exponent wall audit. |
| **4C. 66-Prime Paley–Sárközy Closure** | `FrontierCrowns/PaleyCertCore.lean`, `PaleyP733.lean`..`PaleyP773.lean`, `TripleCrown4a4bAndPaley66.lean` | Balanced-`cut` $S_3$-orbit $O(1)$ GMP bit-packed pure-kernel engine certifying five consecutive primes $P_{733}, P_{757}, P_{761}, P_{769}, P_{773}$ (all $\omega = \alpha = 11$), extending the unbroken certified chain from $61$ primes ($\le 709$) to **66 consecutive $p \equiv 1 \pmod 4$ primes ($\le 773$)** with zero `native_decide`. |
| **5. World-First Tier-11 Rankin & Erdős #142** | `FrontierCrowns/RankinTier11AndErdos142Exclusion.lean` | Exact classical $C_{\mathrm{Rankin}}(11)=352$, complete pure-kernel Tier-11 sweep $k=1025\dots 2048$ ($C_k < 234.614$ and $C_{2048} < 220.286 < 330.503$, extending the unbroken chain to $2{,}046$ consecutive lengths $k=3\dots 2048$), Tier-11 $D=512$ separating half-space ($3^{256}$), zero-Mathlib Behrend sphere, unconditional exclusion of all sublinear power laws $r_k(N) \le C N^{a/b}$, and honest `REDUCTION_ONLY` dyadic reciprocal-sum bridge. |

---

## Independent Reproduction Commands

```bash
# 1. Build all five zero-Mathlib Lean 4.36.0 pillars + Palomar Solution
lake build FrontierCrowns Solution

# 2. Replay all compiled .olean proof terms in a fresh Lean kernel
lake env leanchecker --fresh FrontierCrowns
lake env leanchecker --fresh Solution

# 3. Audit every headline theorem's exact axioms & verify README parity
lake env lean VerifyAxioms.lean > axioms_live.txt
python3 scripts/check_readme_axioms.py axioms_live.txt

# 4. Run AST-enforced zero-float exact integer oracle + live Lean tamper rejection
python3 scripts/verify_all.py --tamper-test

# 5. Verify SHA-256 manifest
sha256sum --strict -c CHECKSUMS.sha256
```

---

## Verbatim Axiom Audit (`VerifyAxioms.lean`)

Every exported headline theorem (`47/47`) is audited by `lake env lean VerifyAxioms.lean` and drift-checked in CI by `scripts/check_readme_axioms.py`:

<!-- AXIOMS_VERBATIM:START -->
```text
'FrontierCrowns.DFlow.dflow_all_k_exact_sandwich' depends on axioms: [propext, Quot.sound]
'FrontierCrowns.DFlow.dflow_all_k_potential_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierCrowns.DFlow.dflow_all_k_d1_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierCrowns.DFlow.dflow_all_prime_plateau_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierCrowns.DFlow.dflow_exact_beta3_d3' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierCrowns.DFlow.dflow_exact_beta3_d4_to_d8' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierCrowns.DFlow.dflow_exact_beta4_d1_to_d3' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierCrowns.DFlow.dflow_all_k_orbit_direction_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierCrowns.DFlow.dflow_all_k_alteration_gate' depends on axioms: [propext, Quot.sound]
'FrontierCrowns.DFlow.dflow_all_k_dyadic_erdos3_bridge' depends on axioms: [propext, Quot.sound]
'FrontierCrowns.DFlow.dflow_beta5_d4_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierCrowns.DFlow.dflow_adversarial_word8_not_d4_safe' depends on axioms: [propext, Quot.sound]
'FrontierCrowns.ShannonAllOdd.shifted_baumert_strong_product_lift_indep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.ShannonAllOdd.shifted_pair_block_weight_exact' depends on axioms: [propext, Quot.sound]
'FrontierCrowns.ShannonAllOdd.gcd_hit_count_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierCrowns.ShannonAllOdd.all_1mod4_d8_shannon_beats_hales' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.ShannonAllOdd.all_3mod4_d8_shannon_beats_hales' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.ShannonAllOdd.all_odd_cycles_ge17_d8_shannon_beats_hales' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.ShannonAllOdd.shannon_3mod4_ahmed_sweep_14_of_14' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.ShannonAllOdd.shannon_3mod4_new_records_c87_to_c135' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.ShannonAllOdd.shannon_boundary_and_adversarial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.FourCBarriers.f2_linear_fiber_card_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierCrowns.FourCBarriers.matrix_half_rank_fiber_collision' depends on axioms: [propext, Quot.sound]
'FrontierCrowns.FourCBarriers.rank1_two_branch_coarea_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.FourCBarriers.signed_quadratic_two_copy_domination' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.FourCBarriers.nonadditive_cap_escape_z5_sq' depends on axioms: [propext, Quot.sound]
'FrontierCrowns.FourCBarriers.nonadditive_cap_escape_f3_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierCrowns.FourCBarriers.collatz_wielandt_subeigen_power_lb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.FourCBarriers.certified_carry_coupled_and_behrend_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.EllenbergGijswijt.f3_rank_nullity' depends on axioms: [propext, Quot.sound]
'FrontierCrowns.EllenbergGijswijt.f3_diagonal_slice_rank_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierCrowns.EllenbergGijswijt.tricolored_sumfree_eg_275510462' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.EllenbergGijswijt.capset_f3_eg_275510462' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierCrowns.FourBPrimePower.paley_prime_square_exact_all_odd_primes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.FourBPrimePower.fourb_q215_cleared_integer_wall_audit' does not depend on any axioms
'FrontierCrowns.TripleCrown4a4bPaley66.crown_4a_eg_275510462' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierCrowns.TripleCrown4a4bPaley66.crown_4b_prime_square_and_q215_wall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.TripleCrown4a4bPaley66.paley_66_consecutive_closure_733_to_773' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.RankinTier11.stage1_to_5_log2_certs' depends on axioms: [propext, Quot.sound]
'FrontierCrowns.RankinTier11.tier11_classical_exact_identities' does not depend on any axioms
'FrontierCrowns.RankinTier11.tier11_all_1024_lengths_beat_rankin_and_obryant' depends on axioms: [propext]
'FrontierCrowns.RankinTier11.tier11_d512_separating_halfspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.RankinTier11.rankin_stage_exponent_fixed_point' depends on axioms: [propext, Quot.sound]
'FrontierCrowns.RankinTier11.behrend_sphere_3ap_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierCrowns.RankinTier11.erdos142_unconditional_sublinear_power_law_exclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierCrowns.RankinTier11.behrend_strictly_below_every_polylog' depends on axioms: [propext, Quot.sound]
'FrontierCrowns.RankinTier11.erdos142_REDUCTION_ONLY_dyadic_reciprocal_convergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
<!-- AXIOMS_VERBATIM:END -->

---

## Repository Layout & Artifacts

- `FrontierCrowns/` — Zero-Mathlib Lean 4.36.0 proof modules across all five pillars
- `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` — Palomar-ready specification and solution target pair
- `VerifyAxioms.lean` — Exhaustive `#print axioms` audit across all `47` headline theorems
- `CLAIMS.md`, `STATEMENT_FIDELITY.md` — Claim-by-claim epistemic ledger and statement-fidelity audit
- `scripts/verify_all.py` — AST-audited zero-float exact integer oracle + live Lean 4.36.0 tamper test
- `scripts/check_readme_axioms.py` — Verbatim README axiom parity guard
- `scripts/generate_paley_certs.py` — Reproducible generator for balanced-`cut` Paley certificates (`P_733..P_773`)
- `paper/main.tex`, `paper/refs.bib` — AMS-LaTeX monograph source
- `dist/Donahue_2026_dflow_allk_shannon_allodd_4cbarriers_eg2755_tier11.pdf` — Frozen release PDF compiled via Tectonic (0 warnings, `0.00 pt` overfull)
- `dist/arxiv_submission.tar.gz` — Clean-room arXiv source bundle
- `CHECKSUMS.sha256` & `evidence/CHECKSUMS.sha256.tsr` — SHA-256 manifest + DigiCert RFC 3161 cryptographic timestamp

## License & Authorship Disclosure

- Code (`FrontierCrowns/`, `*.lean`, `scripts/`, `.github/`): **Apache-2.0** (`LICENSE`)
- Manuscripts, PDFs, and documentation (`paper/`, `dist/`, `*.md`): **CC-BY-4.0**
- AI-Assistance Disclosure: Conceived, directed, audited, and published by Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`). Large language model coding assistants were used to assist with Lean 4 proof engineering, certificate generation scripts, and LaTeX typesetting; every theorem and certificate was independently verified by the Lean 4.36.0 kernel, `leanchecker --fresh`, and the AST-enforced zero-float Python oracle.
