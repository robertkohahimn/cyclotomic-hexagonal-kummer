# Lean 4 / Mathlib Formalization (`CyclotomicHexagonalKummer.lean`)

This directory contains the machine-checked Lean 4 / Mathlib formalization accompanying Paper III, *Optimal Cyclotomic, Pentagonal, and Hexagonal Kummer Covers for the Spectral Height Inequality*.

- **Zero `sorry`s, zero warnings, zero custom axioms:** `#print axioms` reports only `[propext, Classical.choice, Quot.sound]` across all 28 audited theorems.
- **Explicit analytic interfaces:** Bounds depending on `[EMW26, Theorem 3.5]` or `[EMW26, Theorems 1.1 & 1.2(ii)]` are passed explicitly as hypothesis parameters (`LinearSpectralCutoff`, `UniformHeightBound`, `hEMW11`, `hEMW12`).

## Formalized Theorem Inventory

| Section | Lean declaration | Mathematical statement |
| :--- | :--- | :--- |
| §1 | `optimal_YR_eq`, `optimal_YR_eq_inv`, `optimal_YR_lt_inv` | Universal optimal cover identities $`Y_*/R_* = 2 - b_* = 1/(c b_*) < 1/c`$ |
| §1 | `kappa30_formula`, `kappa30_gt_point3239`, `kappa24_gt_point1549` | Exact closed forms and bounds $`\kappa_{30} > 0.3239`$, $`\kappa_{24} > 0.1549`$ |
| §2 | `totient_sq_ge_half` | Elementary bound $`M \le 2\varphi(M)^2`$ for all $`M \ge 1`$ (Theorem 2.2) |
| §3 | `pid30_alpha3_norm`, `pid30_mod2_no_roots`, `pid30_mod3_factorization`, `pid30_mod3_quad_no_roots` | Exact PID norm $`N(-2 - \theta + 2\theta^2) = -9`$ and mod-$`2,3`$ splitting in $`\mathbb{Q}(\zeta_{15})^+`$ |
| §3 | `pid24_disc`, `pid24_g2_norm`, `pid24_g3_norm` | Exact $`\operatorname{disc}(\mathcal{O}_{F_{24}}) = 2304`$ and PID norms $`N(g_2) = -2, N(g_3) = 9`$ |
| §4 | `kummer_k2_coprime_degree` | Universal Kummer $`k = 2`$ criterion: $`\gcd(d, N) = 1 \wedge t^d = u^N \implies t \in (\mathbb{Q}^\times)^N`$ |
| §5 | `not_powerful_of_no_small_prime_divisor` | Deterministic Cube-Root Non-Powerfulness Criterion (Lemma 8.1, certifying $`P_{523}`$) |
| §6 | `halfPellLucas_odd`, `pellLucas_not_powerful` | $`H_n`$ is always odd and $`Q_n = 2 H_n`$ is never powerful |
| §6 | `wagstaff_not_div_5` | $`5 \nmid 2^p + 1`$ for every odd $`p`$ (Corollary 5.4) |
| §6 | `ge_four_cube_implies_six_full` | If $`p \ge 4`$ and $`x^p = U^3`$, then $`x^p`$ is $`6`$-full (Corollary 6.2 Case 2) |
| §6 | `erdos137_large_prime_sq_div`, `erdos137_k3_even_impossible` | Prime isolation for $`p \ge k`$ and impossibility of even $`n`$ at $`k = 3`$ |
| §7 | `finite_powerful_of_linear_cutoff`, `finite_of_uniform_height_bound` | Conditional finiteness deductions from explicit spectral cutoffs |
| §7 | `erdos137_fixed_k_bounded` | Conditional finiteness of Erdős #137 for every fixed $`k \ge 3`$ |
| §7 | `c54_fourth_power_lt`, `pillai4_net_rate_pos`, `repunit_n_ge_10_rate_pos` | Positive net rates for Pillai $`\lvert a x^4 - b y^m \rvert = c`$ ($`c_4^4 < 1.43^4`$) and uniform repunits $`R_n(b)`$ ($`n \ge 10`$) |

## Compilation

Compiled against Lean 4 (`v4.33.1`) and Mathlib:

```bash
lake env lean lean/CyclotomicHexagonalKummer.lean
```
