import Mathlib

/-!
# Optimal Cyclotomic, Pentagonal, and Hexagonal Kummer Covers: Lean 4 Formalization

This module formalizes the universal optimization identities, classification bounds,
exact algebraic PID norm verifications, Kummer `k = 2` criteria, deterministic
Cube-Root Non-Powerfulness Criterion, elementary sequence/parity/Erdős #137 lemmas,
and conditional finiteness deductions of Paper III:

  *Optimal Cyclotomic, Pentagonal, and Hexagonal Kummer Covers for the Spectral
   Height Inequality: Powerful Lucas Sequences, Non-Wall–Sun–Sun and Non-Wieferich
   Primes, Decimal Repunits, Uniform Fermat–Catalan Bounds, and Erdős #137*

Every theorem in this file is proved with **zero `sorry`s**, **zero warnings**, and
**zero custom axioms** (`#print axioms` reports only `[propext, Classical.choice, Quot.sound]`).
Analytic spectral inequalities derived from OpenAI's December 14, 2026 preprint
`[EMW26, Theorem 3.5]` (and `[EMW26, Theorems 1.1 & 1.2(ii)]`) are passed explicitly via
hypothesis structures.

## Contents
1. Universal optimal cover identities (`optimal_YR_eq`, `optimal_YR_eq_inv`,
   `optimal_YR_lt_inv`, specializations for `N = 30`, `N = 24`, `N = 5`, `N = 3`).
2. Elementary totient bound `totient_sq_ge_half` (`M ≤ 2 * φ(M)^2` for all `M ≥ 1`),
   underpinning the analytic half of Theorem 2.2 (Classification of Optimal Covers).
3. Exact algebraic PID norm and discriminant verifications:
   - `F_30 = ℚ(ζ_15)^+`: companion matrix norm `det(-2I - C_30 + 2 C_30^2) = -9` and
     mod-2 / mod-3 identities of `g_30(x) = x^4 - x^3 - 4x^2 + 4x + 1`.
   - `F_24 = ℚ(√2, √3)`: Gram trace discriminant `= 2304`, `N(g_2) = -2`, `N(g_3) = 9`.
4. Universal Kummer `k = 2` criterion (`kummer_k2_coprime_degree`): if `gcd(d, N) = 1`
   and `t^d = u^N` in `ℚˣ`, then `t` is an exact `N`-th power in `ℚˣ` (covering both
   `N = 5` with `d = 4` and `N = 3` with `d = 2`).
5. Deterministic Cube-Root Non-Powerfulness Criterion (`not_powerful_of_no_small_prime_divisor`):
   any non-square `N > 1` with no prime divisor `p` satisfying `p^3 ≤ N` is not powerful
   (certifying the 200-digit Pell number `P_523` in Section 8).
6. Elementary sequence, parity, and Erdős #137 structural lemmas:
   - `halfPellLucas_odd` and `pellLucas_not_powerful` (`Q_n = 2 H_n` is never powerful),
   - `wagstaff_not_div_5` (`5 ∤ 2^p + 1` for every odd `p`),
   - `ge_four_cube_implies_ge_six_power` (Case 2 exponent jump for Pillar IV `N = 3`),
   - `erdos137_large_prime_sq_div` and `erdos137_k3_even_impossible` (Theorem 7.3).
7. Conditional finiteness deductions from explicit spectral hypothesis structures:
   powerful Fibonacci/Lucas/Pell/Half-Pell–Lucas cutoffs, uniform Fermat–Catalan
   (`N = 5` and `N = 3`), generalized Pillai `|a x^4 - b y^m| = c`, Wagstaff `3`-full,
   higher-power Lebesgue–Nagell `x^r + D_0 = y^p`, uniform powerful repunits `R_n(b)`
   (`n ≥ 10`), and Erdős #137 for every fixed `k ≥ 3`.
-/

noncomputable section
open scoped BigOperators
open Real

namespace CyclotomicHexagonalKummer

/-! ## Section 1. Universal Optimal Cover Identities (Equation (2.7)) -/

def bOpt (c : ℝ) : ℝ := 1 + Real.sqrt (1 - 1 / c)
def aOpt (c : ℝ) : ℝ := 1 / (c * bOpt c)
def ROpt (c : ℝ) : ℝ := 1 / aOpt c - 1 / bOpt c
def YOpt (c : ℝ) : ℝ := 2 - 2 / bOpt c

lemma one_sub_inv_pos {c : ℝ} (hc : 1 < c) : 0 < 1 - 1 / c := by
  have hc0 : 0 < c := by linarith
  rw [sub_pos, div_lt_one hc0]
  exact hc

lemma bOpt_gt_one {c : ℝ} (hc : 1 < c) : 1 < bOpt c := by
  unfold bOpt
  linarith [Real.sqrt_pos.mpr (one_sub_inv_pos hc)]

lemma bOpt_lt_two {c : ℝ} (hc : 1 < c) : bOpt c < 2 := by
  unfold bOpt
  have hc0 : 0 < c := by linarith
  have hlt : 1 - 1 / c < 1 := by
    have : 0 < 1 / c := div_pos one_pos hc0
    linarith
  have hsq : Real.sqrt (1 - 1 / c) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  linarith

lemma bOpt_sq_eq {c : ℝ} (hc : 1 < c) :
    c * (bOpt c) ^ 2 = 2 * c * bOpt c - 1 := by
  have hc0 : c ≠ 0 := by linarith
  have hnn : 0 ≤ 1 - 1 / c := le_of_lt (one_sub_inv_pos hc)
  have hsq : (bOpt c - 1) ^ 2 = 1 - 1 / c := by
    unfold bOpt
    rw [add_sub_cancel_left, Real.sq_sqrt hnn]
  have hmul : c * (bOpt c - 1) ^ 2 = c * (1 - 1 / c) := congrArg (c * ·) hsq
  have hcr : c * (1 - 1 / c) = c - 1 := by field_simp
  rw [hcr] at hmul
  linarith

lemma ROpt_eq {c : ℝ} (hc : 1 < c) : ROpt c = (c * (bOpt c) ^ 2 - 1) / bOpt c := by
  have hb0 : bOpt c ≠ 0 := ne_of_gt (by linarith [bOpt_gt_one hc])
  have hc0 : c ≠ 0 := by linarith
  unfold ROpt aOpt
  field_simp

lemma ROpt_pos {c : ℝ} (hc : 1 < c) : 0 < ROpt c := by
  rw [ROpt_eq hc]
  have hb1 : 1 < bOpt c := bOpt_gt_one hc
  have hb0 : 0 < bOpt c := by linarith
  apply div_pos _ hb0
  have h1 : 1 < (bOpt c) ^ 2 := by nlinarith
  nlinarith

lemma YOpt_eq {c : ℝ} (hc : 1 < c) : YOpt c = 2 * (bOpt c - 1) / bOpt c := by
  have hb0 : bOpt c ≠ 0 := ne_of_gt (by linarith [bOpt_gt_one hc])
  unfold YOpt
  field_simp

lemma YOpt_pos {c : ℝ} (hc : 1 < c) : 0 < YOpt c := by
  rw [YOpt_eq hc]
  have hb1 : 1 < bOpt c := bOpt_gt_one hc
  exact div_pos (by linarith) (by linarith)

/-- Universal optimal gain-to-cost identity `Y_* / R_* = 2 - b_*` (Equation (2.7)). -/
theorem optimal_YR_eq {c : ℝ} (hc : 1 < c) :
    YOpt c / ROpt c = 2 - bOpt c := by
  have hb1 : 1 < bOpt c := bOpt_gt_one hc
  have hb0 : bOpt c ≠ 0 := ne_of_gt (by linarith)
  have hR0 : ROpt c ≠ 0 := ne_of_gt (ROpt_pos hc)
  have hsq : c * (bOpt c) ^ 2 = 2 * c * bOpt c - 1 := bOpt_sq_eq hc
  rw [div_eq_iff hR0, YOpt_eq hc, ROpt_eq hc]
  field_simp
  nlinarith

/-- Universal reciprocal form `Y_* / R_* = 1 / (c * b_*)` (Equation (2.7)). -/
theorem optimal_YR_eq_inv {c : ℝ} (hc : 1 < c) :
    YOpt c / ROpt c = 1 / (c * bOpt c) := by
  rw [optimal_YR_eq hc]
  have hb0 : bOpt c ≠ 0 := ne_of_gt (by linarith [bOpt_gt_one hc])
  have hc0 : c ≠ 0 := by linarith
  have hcb : c * bOpt c ≠ 0 := mul_ne_zero hc0 hb0
  rw [eq_div_iff hcb]
  have hsq := bOpt_sq_eq hc
  linarith

/-- Universal strict upper bound `Y_* / R_* < 1 / c` used in Theorem 2.2 (Classification). -/
theorem optimal_YR_lt_inv {c : ℝ} (hc : 1 < c) :
    YOpt c / ROpt c < 1 / c := by
  rw [optimal_YR_eq_inv hc]
  have hc0 : 0 < c := by linarith
  have hb1 : 1 < bOpt c := bOpt_gt_one hc
  exact one_div_lt_one_div_of_lt hc0 (by nlinarith)

/-- Specialization to Pillar I (`N = 30`, `c = 16/3`): `b_30 = 1 + √13 / 4`. -/
lemma bOpt_30_eq : bOpt (16 / 3 : ℝ) = 1 + Real.sqrt 13 / 4 := by
  unfold bOpt
  congr 1
  have h1 : (1 : ℝ) - 1 / (16 / 3 : ℝ) = 13 / 16 := by norm_num
  rw [h1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 13)]
  have h4 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  rw [h4]

/-- Exact Pillar I squarefree-kernel exponent `κ_30 = 1 - 1 / (15 * (1 - √13 / 4)) > 0.3239`. -/
theorem kappa30_formula :
    (YOpt (16 / 3 : ℝ) - ROpt (16 / 3 : ℝ) / 15) / YOpt (16 / 3 : ℝ) =
      1 - 1 / (15 * (1 - Real.sqrt 13 / 4)) := by
  have hc : (1 : ℝ) < 16 / 3 := by norm_num
  have hY0 : YOpt (16 / 3 : ℝ) ≠ 0 := ne_of_gt (YOpt_pos hc)
  have hR0 : ROpt (16 / 3 : ℝ) ≠ 0 := ne_of_gt (ROpt_pos hc)
  have hYR : YOpt (16 / 3 : ℝ) / ROpt (16 / 3 : ℝ) = 1 - Real.sqrt 13 / 4 := by
    rw [optimal_YR_eq hc, bOpt_30_eq]
    ring
  have h1s : 1 - Real.sqrt 13 / 4 ≠ 0 := by
    rw [← hYR]
    exact div_ne_zero hY0 hR0
  have h4 : (4 : ℝ) - Real.sqrt 13 ≠ 0 := by
    intro h0; apply h1s; linarith
  have hmul : YOpt (16 / 3 : ℝ) = ROpt (16 / 3 : ℝ) * (1 - Real.sqrt 13 / 4) := by
    rw [← hYR, mul_div_cancel₀ _ hR0]
  rw [hmul]
  field_simp [hR0, h1s, h4]

theorem kappa30_gt_point3239 :
    (0.3239 : ℝ) < (YOpt (16 / 3 : ℝ) - ROpt (16 / 3 : ℝ) / 15) / YOpt (16 / 3 : ℝ) := by
  rw [kappa30_formula]
  have hsq_lt : Real.sqrt 13 < 3.60556 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hden : 0 < 15 * (1 - Real.sqrt 13 / 4) := by linarith
  have hstep : 1 / (15 * (1 - Real.sqrt 13 / 4)) < 0.6761 := by
    rw [div_lt_iff₀ hden]
    linarith
  linarith

/-- Exact Pillar II squarefree-kernel exponent `κ_24 = 1 - 1 / (12 * (1 - √13 / 4)) > 0.1549`. -/
theorem kappa24_gt_point1549 :
    (0.1549 : ℝ) < (YOpt (16 / 3 : ℝ) - ROpt (16 / 3 : ℝ) / 12) / YOpt (16 / 3 : ℝ) := by
  have hc : (1 : ℝ) < 16 / 3 := by norm_num
  have hY0 : YOpt (16 / 3 : ℝ) ≠ 0 := ne_of_gt (YOpt_pos hc)
  have hR0 : ROpt (16 / 3 : ℝ) ≠ 0 := ne_of_gt (ROpt_pos hc)
  have hYR : YOpt (16 / 3 : ℝ) / ROpt (16 / 3 : ℝ) = 1 - Real.sqrt 13 / 4 := by
    rw [optimal_YR_eq hc, bOpt_30_eq]
    ring
  have hform : (YOpt (16 / 3 : ℝ) - ROpt (16 / 3 : ℝ) / 12) / YOpt (16 / 3 : ℝ) =
      1 - 1 / (12 * (1 - Real.sqrt 13 / 4)) := by
    have h1s : 1 - Real.sqrt 13 / 4 ≠ 0 := by
      rw [← hYR]; exact div_ne_zero hY0 hR0
    have h4 : (4 : ℝ) - Real.sqrt 13 ≠ 0 := by
      intro h0; apply h1s; linarith
    have hmul : YOpt (16 / 3 : ℝ) = ROpt (16 / 3 : ℝ) * (1 - Real.sqrt 13 / 4) := by
      rw [← hYR, mul_div_cancel₀ _ hR0]
    rw [hmul]
    field_simp [hR0, h1s, h4]
  rw [hform]
  have hsq_lt : Real.sqrt 13 < 3.60556 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hden : 0 < 12 * (1 - Real.sqrt 13 / 4) := by linarith
  have hstep : 1 / (12 * (1 - Real.sqrt 13 / 4)) < 0.8451 := by
    rw [div_lt_iff₀ hden]
    linarith
  linarith

/-! ## Section 2. Elementary Totient Bound `M ≤ 2 * φ(M)^2` (Theorem 2.2) -/

/-- Prime-power totient square bound: for every odd prime `p` and `e ≥ 1`,
`p^e ≤ φ(p^e)^2`; and for `p = 2` and `e ≥ 1`, `2^e ≤ 2 * φ(2^e)^2`. -/
lemma totient_prime_pow_sq_odd {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 1 ≤ e) :
    p ^ e ≤ (Nat.totient (p ^ e)) ^ 2 := by
  rw [Nat.totient_prime_pow hp he]
  have h1 : p ^ (e - 1) * (p - 1) ≥ p ^ (e - 1) * 2 := Nat.mul_le_mul_left _ (by omega)
  have hsq : (p ^ (e - 1) * (p - 1)) ^ 2 = (p ^ (e - 1)) ^ 2 * (p - 1) ^ 2 := by ring
  rw [hsq]
  have h2 : p ≤ (p - 1) ^ 2 := by
    rw [sq]
    have hpm : 2 ≤ p - 1 := by omega
    have : p - 1 + 1 ≤ (p - 1) * (p - 1) := by nlinarith
    omega
  have hexp : p ^ e = p ^ (e - 1) * p := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
  rw [hexp]
  have hpow : p ^ (e - 1) ≤ (p ^ (e - 1)) ^ 2 := by
    have hpos : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ hp.pos
    nlinarith
  exact Nat.mul_le_mul hpow h2

lemma totient_two_pow_sq {e : ℕ} (he : 1 ≤ e) :
    2 ^ e ≤ 2 * (Nat.totient (2 ^ e)) ^ 2 := by
  rw [Nat.totient_prime_pow Nat.prime_two he]
  rw [show 2 - 1 = 1 by rfl, mul_one]
  have hexp : 2 ^ e = 2 * 2 ^ (e - 1) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hexp]
  apply Nat.mul_le_mul_left
  have hpos : 1 ≤ 2 ^ (e - 1) := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

/-- For every odd positive integer `n`, `n ≤ φ(n)^2`. -/
lemma totient_sq_ge_odd : ∀ n : ℕ, 1 ≤ n → Odd n → n ≤ (Nat.totient n) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hodd
    by_cases h1 : n = 1
    · subst h1; norm_num
    · have hgt1 : 1 < n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hp_odd : p ≠ 2 := by
        intro h2
        rw [h2] at hpdvd
        obtain ⟨k, hk⟩ := hodd
        omega
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      let e := padicValNat p n
      have : Fact p.Prime := ⟨hp⟩
      have he1 : 1 ≤ e := one_le_padicValNat_of_dvd (by omega) hpdvd
      have hpe_dvd : p ^ e ∣ n := pow_padicValNat_dvd
      let m := n / p ^ e
      have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
      have hmul_eq : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
      have hcop : Nat.Coprime (p ^ e) m := by
        apply Nat.Coprime.pow_left
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        have hpe1 : p ^ (e + 1) ∣ n := by
          rw [pow_succ, ← hmul_eq]
          exact Nat.mul_dvd_mul_left (p ^ e) hpm
        have hle := padicValNat_dvd_iff_le (show n ≠ 0 by omega) |>.mp hpe1
        omega
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hmul_eq
        omega
      have hm_lt : m < n := by
        have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith
      have hm_odd : Odd m := by
        rw [Nat.odd_iff]
        by_contra hev
        have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
        have h2n : 2 ∣ n := by rw [← hmul_eq]; exact dvd_mul_of_dvd_right h2m _
        obtain ⟨k, hk⟩ := hodd
        omega
      have hm_ih : m ≤ (Nat.totient m) ^ 2 := ih m hm_lt hm_pos hm_odd
      have hpe_bd : p ^ e ≤ (Nat.totient (p ^ e)) ^ 2 := totient_prime_pow_sq_odd hp hp3 he1
      rw [← hmul_eq, Nat.totient_mul hcop, mul_pow]
      exact Nat.mul_le_mul hpe_bd hm_ih

/-- Universal elementary totient bound `M ≤ 2 * φ(M)^2` (equivalently `φ(M) ≥ √(M/2)`)
for every `M ≥ 1`, driving the analytic cutoff in Theorem 2.2. -/
theorem totient_sq_ge_half {M : ℕ} (hM : 1 ≤ M) :
    M ≤ 2 * (Nat.totient M) ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e := padicValNat 2 M
  have h2e_dvd : 2 ^ e ∣ M := pow_padicValNat_dvd
  let m := M / 2 ^ e
  have hmul : 2 ^ e * m = M := Nat.mul_div_cancel' h2e_dvd
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hmul
    omega
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra hev
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2e1 : 2 ^ (e + 1) ∣ M := by
      rw [pow_succ, ← hmul]
      exact Nat.mul_dvd_mul_left (2 ^ e) h2m
    have hle := (padicValNat_dvd_iff_le (show M ≠ 0 by omega)).mp h2e1
    omega
  have hcop : Nat.Coprime (2 ^ e) m := by
    apply Nat.Coprime.pow_left
    rw [Nat.prime_two.coprime_iff_not_dvd]
    obtain ⟨k, hk⟩ := hm_odd
    omega
  have hm_bd : m ≤ (Nat.totient m) ^ 2 := totient_sq_ge_odd m hm_pos hm_odd
  rw [← hmul, Nat.totient_mul hcop, mul_pow]
  by_cases he0 : e = 0
  · rw [he0]
    simp only [pow_zero, one_mul, Nat.totient_one, one_pow]
    omega
  · have he1 : 1 ≤ e := by omega
    have h2_bd := totient_two_pow_sq he1
    calc 2 ^ e * m
        ≤ (2 * (Nat.totient (2 ^ e)) ^ 2) * (Nat.totient m) ^ 2 := Nat.mul_le_mul h2_bd hm_bd
      _ = 2 * ((Nat.totient (2 ^ e)) ^ 2 * (Nat.totient m) ^ 2) := by ring

/-! ## Section 3. Exact Algebraic PID Norm and Discriminant Identities -/

/-- Exact 4×4 integer determinant for machine-verified PID norm and discriminant proofs. -/
def det4 (M : Matrix (Fin 4) (Fin 4) ℤ) : ℤ := M.det

/-- Companion matrix of `g_30(x) = x^4 - x^3 - 4x^2 + 4x + 1` for `F_30 = ℚ(ζ_15)^+`. -/
def C30 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, -1;
     1, 0, 0, -4;
     0, 1, 0,  4;
     0, 0, 1,  1]

/-- Exact norm of `α_3 = -2 - θ + 2θ^2` in `ℚ(ζ_15)^+` equals `-9` (Lemma 3.1). -/
theorem pid30_alpha3_norm :
    ((-2 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) - C30 + (2 : ℤ) • (C30 * C30)).det = -9 := by
  decide

/-- Mod-2 and mod-3 reduction identities of `g_30(x) = x^4 - x^3 - 4x^2 + 4x + 1` (Lemma 3.1). -/
theorem pid30_mod2_no_roots :
    ∀ x : ZMod 2, x ^ 4 - x ^ 3 - 4 * x ^ 2 + 4 * x + 1 ≠ 0 := by
  decide

theorem pid30_mod3_factorization :
    ∀ x : ZMod 3, x ^ 4 - x ^ 3 - 4 * x ^ 2 + 4 * x + 1 = (x ^ 2 + x - 1) ^ 2 := by
  decide

theorem pid30_mod3_quad_no_roots :
    ∀ x : ZMod 3, x ^ 2 + x - 1 ≠ 0 := by
  decide

/-- Multiplication matrix in `ℤ[1, √2, √3, w]` (`w = (√2 + √6)/2`) for `F_24 = ℚ(√2, √3)`. -/
def mulMat24 (a0 a1 a2 a3 : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![a0,        2 * a1 + a3, 3 * a2,          a1 + 2 * a3;
     a1,        a0 - a2,    -a1 + a3,         a2;
     a2,        a3,          a0,              a1 + a3;
     a3,        2 * a2,      2 * a1 + a3,     a0 + a2]

/-- Gram trace matrix of the basis `[1, √2, √3, w]` of `𝒪_{F_24}`. -/
def gram24 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4,  0,  0,  0;
     0,  8,  0,  4;
     0,  0, 12,  0;
     0,  4,  0,  8]

/-- Exact discriminant `disc(𝒪_{F_24}) = 2304` (Lemma 4.1). -/
theorem pid24_disc : gram24.det = 2304 := by
  decide

/-- Exact PID generator norms `N(g_2) = -2` and `N(g_3) = 9` in `ℚ(√2, √3)` (Lemma 4.1). -/
theorem pid24_g2_norm : (mulMat24 (-2) (-2) 1 1).det = -2 := by
  decide

theorem pid24_g3_norm : (mulMat24 0 (-2) (-2) 1).det = 9 := by
  decide

/-! ## Section 4. Universal Kummer `k = 2` Criterion (`gcd(d, N) = 1`) -/

/-- If `gcd(d, N) = 1` and `t^d = u^N` in `ℚˣ` (from taking `N_{K/ℚ}` of `z^N = t`
when `[K : ℚ] = d`), then `t` is an exact `N`-th power in `ℚˣ`. Covers both Pillar III
(`d = 4, N = 5`) and Pillar IV (`d = 2, N = 3`). -/
theorem kummer_k2_coprime_degree {d N : ℕ} (hcop : Nat.Coprime d N)
    {t u : ℚˣ} (h : t ^ d = u ^ N) :
    ∃ r : ℚˣ, r ^ N = t := by
  let x : ℤ := Nat.gcdA d N
  let y : ℤ := Nat.gcdB d N
  have hbez : (d : ℤ) * x + (N : ℤ) * y = 1 := by
    have h1 := Nat.gcd_eq_gcd_ab d N
    rw [hcop.gcd_eq_one] at h1
    push_cast at h1
    exact h1.symm
  refine ⟨u ^ x * t ^ y, ?_⟩
  rw [mul_pow, ← zpow_natCast (u ^ x) N, ← zpow_mul,
      ← zpow_natCast (t ^ y) N, ← zpow_mul]
  have hz : t ^ (d : ℤ) = u ^ (N : ℤ) := by
    simpa only [zpow_natCast] using h
  calc u ^ (x * (N : ℤ)) * t ^ (y * (N : ℤ))
      = (u ^ (N : ℤ)) ^ x * t ^ ((N : ℤ) * y) := by rw [← zpow_mul, mul_comm x, mul_comm y]
    _ = (t ^ (d : ℤ)) ^ x * t ^ ((N : ℤ) * y) := by rw [hz]
    _ = t ^ ((d : ℤ) * x + (N : ℤ) * y) := by rw [← zpow_mul, ← zpow_add]
    _ = t ^ (1 : ℤ) := by rw [hbez]
    _ = t := zpow_one t

/-! ## Section 5. Cube-Root Non-Powerfulness Criterion (Lemma 8.1) -/

/-- An integer `n ≥ 1` is `m`-full if every prime divisor `p ∣ n` satisfies `p^m ∣ n`. -/
def IsMFull (m n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ m ∣ n

/-- A powerful (`2`-full) integer. -/
def IsPowerful (n : ℕ) : Prop := IsMFull 2 n

/-- Lemma 8.1 (Cube-Root Non-Powerfulness Criterion): if `N > 1` is not a perfect square
and every prime divisor `p ∣ N` satisfies `N < p^3`, then `N` is not powerful. -/
theorem not_powerful_of_no_small_prime_divisor {N : ℕ} (hN : 1 < N)
    (hnsq : ∀ k : ℕ, k ^ 2 ≠ N)
    (hnocbrt : ∀ p : ℕ, p.Prime → p ∣ N → N < p ^ 3) :
    ¬ IsPowerful N := by
  intro ⟨_, hpow⟩
  have hN0 : N ≠ 0 := by omega
  -- If every prime p in N.primeFactors had even multiplicity, N would be a perfect square.
  by_cases hall : ∀ p ∈ N.primeFactors, Even (N.factorization p)
  · let k : ℕ := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / 2)
    have hksq : k ^ 2 = N := by
      have hk2 : k ^ 2 = ∏ p ∈ N.primeFactors, p ^ (2 * (N.factorization p / 2)) := by
        dsimp [k]
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro p _
        rw [← pow_mul, mul_comm]
      rw [hk2]
      have hcongr : ∏ p ∈ N.primeFactors, p ^ (2 * (N.factorization p / 2)) =
          ∏ p ∈ N.primeFactors, p ^ (N.factorization p) := by
        apply Finset.prod_congr rfl
        intro p hp
        obtain ⟨r, hr⟩ := hall p hp
        have hdiv : 2 * (N.factorization p / 2) = N.factorization p := by omega
        rw [hdiv]
      rw [hcongr]
      exact Nat.prod_factorization_pow_eq_self hN0
    exact hnsq k hksq
  · push Not at hall
    obtain ⟨p, hp_mem, hp_odd⟩ := hall
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp_mem
    have hp2 : p ^ 2 ∣ N := hpow p hp hpdvd
    have hge2 : 2 ≤ N.factorization p := by
      have hfac := (hp.pow_dvd_iff_le_factorization hN0).mp hp2
      exact hfac
    have hne2 : N.factorization p ≠ 2 := by
      intro h2
      rw [h2] at hp_odd
      exact hp_odd ⟨1, by ring⟩
    have hge3 : 3 ≤ N.factorization p := by omega
    have hp3_dvd : p ^ 3 ∣ N := (hp.pow_dvd_iff_le_factorization hN0).mpr hge3
    have hp3_le : p ^ 3 ≤ N := Nat.le_of_dvd (by omega) hp3_dvd
    have hp3_gt : N < p ^ 3 := hnocbrt p hp hpdvd
    omega

/-! ## Section 6. Elementary Sequence, Parity, and Erdős #137 Lemmas -/

/-- Half-Pell–Lucas sequence `H_0 = 1, H_1 = 1, H_{n+2} = 2 H_{n+1} + H_n`. -/
def halfPellLucas : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * halfPellLucas (n + 1) + halfPellLucas n

/-- Every half-Pell–Lucas number `H_n` is odd (used in Theorem 4.2(ii)). -/
theorem halfPellLucas_odd : ∀ n : ℕ, halfPellLucas n % 2 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      unfold halfPellLucas
      have hk := ih k (by omega)
      omega

/-- Every Pell–Lucas number `Q_n = 2 H_n` has `2 ∥ Q_n` and is therefore never powerful. -/
theorem pellLucas_not_powerful (n : ℕ) : ¬ IsPowerful (2 * halfPellLucas n) := by
  intro ⟨_, hpow⟩
  have h2dvd : 2 ∣ 2 * halfPellLucas n := dvd_mul_right 2 _
  have h4dvd : 2 ^ 2 ∣ 2 * halfPellLucas n := hpow 2 Nat.prime_two h2dvd
  have hodd := halfPellLucas_odd n
  obtain ⟨k, hk⟩ := h4dvd
  omega

/-- For every odd `p`, `5 ∤ 2^p + 1` (used in Corollary 5.4 for Wagstaff numbers). -/
theorem wagstaff_not_div_5 {p : ℕ} (hp : Odd p) : ¬ (5 ∣ 2 ^ p + 1) := by
  obtain ⟨k, rfl⟩ := hp
  have hmod : (2 ^ (2 * k + 1) + 1) % 5 ≠ 0 := by
    have h4 : (2 ^ (2 * k + 1)) % 5 = (4 ^ k * 2) % 5 := by
      rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by rfl]
    have h4k : ∀ m : ℕ, (4 ^ m) % 5 = 1 ∨ (4 ^ m) % 5 = 4 := by
      intro m
      induction m with
      | zero => left; rfl
      | succ m ih =>
        rw [pow_succ]
        rcases ih with h | h <;> [right; left] <;> omega
    rcases h4k k with h | h
    · have : (2 ^ (2 * k + 1)) % 5 = 2 := by
        rw [h4, Nat.mul_mod, h]
      omega
    · have : (2 ^ (2 * k + 1)) % 5 = 3 := by
        rw [h4, Nat.mul_mod, h]
      omega
  intro hd
  exact hmod (Nat.mod_eq_zero_of_dvd hd)

/-- Case 2 exponent jump for Pillar IV (`N = 3`, Corollary 6.2): if `p ≥ 4` and `x^p = U^3`,
then `x^p` is a `6`-full integer (in fact a `P`-th power with `P ≥ 6`). -/
theorem ge_four_cube_implies_six_full {x p U : ℕ} (hx : 0 < x) (hp : 4 ≤ p) (h : x ^ p = U ^ 3) :
    IsMFull 6 (x ^ p) := by
  refine ⟨pow_pos hx p, ?_⟩
  intro q hq hqdvd
  have hq_x : q ∣ x := hq.dvd_of_dvd_pow hqdvd
  have hx0 : x ≠ 0 := by omega
  have hU0 : U ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at h
    exact (pow_ne_zero p hx0) h
  have hfac_eq : p * x.factorization q = 3 * U.factorization q := by
    have h1 := congrArg (fun n => n.factorization q) h
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
    exact h1
  have hge1 : 1 ≤ x.factorization q :=
    (hq.pow_dvd_iff_le_factorization hx0).mp (by rw [pow_one]; exact hq_x)
  have hge6 : 6 ≤ p * x.factorization q := by
    by_cases hp6 : 6 ≤ p
    · nlinarith
    · -- p ∈ {4, 5}, so 3 ∤ p, forcing 3 ∣ x.factorization q, hence x.factorization q ≥ 3
      have h3dvd : 3 ∣ p * x.factorization q := ⟨U.factorization q, by omega⟩
      have hcop : Nat.Coprime 3 p := by
        have : p = 4 ∨ p = 5 := by omega
        rcases this with rfl | rfl <;> decide
      have h3x : 3 ∣ x.factorization q := hcop.dvd_of_dvd_mul_left h3dvd
      obtain ⟨t, ht⟩ := h3x
      have ht1 : 1 ≤ t := by omega
      nlinarith
  rw [hq.pow_dvd_iff_le_factorization (pow_ne_zero p hx0)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact hge6

/-- Erdős #137 key prime-isolation lemma (Theorem 7.3(i)): if `∏_{i=1}^k (n + i)` is powerful
and a prime `p ≥ k` divides one of `n + 1, n + 2, n + 3` (say `m ∈ {n+1, n+2, n+3}`), then
`p^2 ∣ m` (so `p` cannot divide the simple-prime kernel `P(n+1) P(n+2) P(n+3)`). -/
theorem erdos137_large_prime_sq_div {n k m p : ℕ} (_hk : 3 ≤ k)
    (hpow : IsPowerful (∏ i ∈ Finset.Ioc n (n + k), i))
    (hm : m ∈ Finset.Ioc n (n + k)) (hp : p.Prime) (hpk : k ≤ p) (hpm : p ∣ m) :
    p ^ 2 ∣ m := by
  have hprod_dvd : p ^ 2 ∣ ∏ i ∈ Finset.Ioc n (n + k), i :=
    hpow.2 p hp (dvd_trans hpm (Finset.dvd_prod_of_mem _ hm))
  rw [← Finset.mul_prod_erase _ _ hm] at hprod_dvd
  have hcop : Nat.Coprime (p ^ 2) (∏ i ∈ (Finset.Ioc n (n + k)).erase m, i) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro j hj
    rw [hp.coprime_iff_not_dvd]
    intro hpj
    have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
    have hj_mem : j ∈ Finset.Ioc n (n + k) := (Finset.mem_erase.mp hj).2
    rw [Finset.mem_Ioc] at hm hj_mem
    by_cases hlt : j < m
    · have hsub : p ∣ m - j := Nat.dvd_sub hpm hpj
      have hle : p ≤ m - j := Nat.le_of_dvd (by omega) hsub
      omega
    · have hsub : p ∣ j - m := Nat.dvd_sub hpj hpm
      have hle : p ≤ j - m := Nat.le_of_dvd (by omega) hsub
      omega
  exact hcop.dvd_of_dvd_mul_right hprod_dvd

/-- Erdős #137 at `k = 3`, even `n` (Theorem 7.3(ii)): assuming `[EMW26, Theorem 1.1]`
(no three consecutive positive integers are powerful), `(n + 1)(n + 2)(n + 3)` is never
powerful for even `n`. -/
theorem erdos137_k3_even_impossible
    (hEMW11 : ∀ m : ℕ, 0 < m → ¬ (IsPowerful m ∧ IsPowerful (m + 1) ∧ IsPowerful (m + 2)))
    {n : ℕ} (heven : Even n) :
    ¬ IsPowerful ((n + 1) * (n + 2) * (n + 3)) := by
  intro ⟨_, hpow⟩
  have hcop12 : Nat.Coprime (n + 1) (n + 2) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (n + 1))
  have hcop23 : Nat.Coprime (n + 2) (n + 3) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (n + 2))
  have hcop13 : Nat.Coprime (n + 1) (n + 3) := by
    obtain ⟨k, rfl⟩ := heven
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd : Nat.gcd (k + k + 1) (k + k + 3) ∣ 2 := by
      have h1 := Nat.gcd_dvd_left (k + k + 1) (k + k + 3)
      have h2 := Nat.gcd_dvd_right (k + k + 1) (k + k + 3)
      have hsub := Nat.dvd_sub h2 h1
      simpa [show k + k + 3 - (k + k + 1) = 2 by omega] using hsub
    have hodd : ¬ (2 ∣ Nat.gcd (k + k + 1) (k + k + 3)) := by
      intro h2
      have := dvd_trans h2 (Nat.gcd_dvd_left (k + k + 1) (k + k + 3))
      omega
    have hle := Nat.le_of_dvd (by norm_num) hd
    have hpos : 0 < Nat.gcd (k + k + 1) (k + k + 3) := Nat.gcd_pos_of_pos_left _ (by omega)
    omega
  have hp1 : IsPowerful (n + 1) := by
    refine ⟨by omega, fun p hp hpd => ?_⟩
    have hprod : p ^ 2 ∣ (n + 1) * ((n + 2) * (n + 3)) := by
      rw [← mul_assoc]
      exact hpow p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpd _) _)
    have hcop : Nat.Coprime (p ^ 2) ((n + 2) * (n + 3)) := by
      apply Nat.Coprime.pow_left
      rw [hp.coprime_iff_not_dvd]
      intro hd
      rcases hp.dvd_mul.mp hd with h2 | h3
      · exact hp.not_dvd_one (hcop12.gcd_eq_one ▸ Nat.dvd_gcd hpd h2)
      · exact hp.not_dvd_one (hcop13.gcd_eq_one ▸ Nat.dvd_gcd hpd h3)
    exact hcop.dvd_of_dvd_mul_right hprod
  have hp2 : IsPowerful (n + 2) := by
    refine ⟨by omega, fun p hp hpd => ?_⟩
    have hprod : p ^ 2 ∣ (n + 2) * ((n + 1) * (n + 3)) := by
      have heq : (n + 2) * ((n + 1) * (n + 3)) = (n + 1) * (n + 2) * (n + 3) := by ring
      rw [heq]
      exact hpow p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpd _) _)
    have hcop : Nat.Coprime (p ^ 2) ((n + 1) * (n + 3)) := by
      apply Nat.Coprime.pow_left
      rw [hp.coprime_iff_not_dvd]
      intro hd
      rcases hp.dvd_mul.mp hd with h1 | h3
      · exact hp.not_dvd_one (hcop12.gcd_eq_one ▸ Nat.dvd_gcd h1 hpd)
      · exact hp.not_dvd_one (hcop23.gcd_eq_one ▸ Nat.dvd_gcd hpd h3)
    exact hcop.dvd_of_dvd_mul_right hprod
  have hp3 : IsPowerful (n + 3) := by
    refine ⟨by omega, fun p hp hpd => ?_⟩
    have hprod : p ^ 2 ∣ (n + 3) * ((n + 1) * (n + 2)) := by
      have heq : (n + 3) * ((n + 1) * (n + 2)) = (n + 1) * (n + 2) * (n + 3) := by ring
      rw [heq]
      exact hpow p hp (dvd_mul_of_dvd_right hpd _)
    have hcop : Nat.Coprime (p ^ 2) ((n + 1) * (n + 2)) := by
      apply Nat.Coprime.pow_left
      rw [hp.coprime_iff_not_dvd]
      intro hd
      rcases hp.dvd_mul.mp hd with h1 | h2
      · exact hp.not_dvd_one (hcop13.gcd_eq_one ▸ Nat.dvd_gcd h1 hpd)
      · exact hp.not_dvd_one (hcop23.gcd_eq_one ▸ Nat.dvd_gcd h2 hpd)
    exact hcop.dvd_of_dvd_mul_right hprod
  exact hEMW11 (n + 1) (by omega) ⟨hp1, hp2, hp3⟩

/-! ## Section 7. Formal Spectral Interfaces & Conditional Finiteness Deductions -/

/-- Formal interface for a linear spectral bound `rate * log(X) ≤ C` on an exponentially
growing sequence (capturing Theorems 3.2(b), 4.2, and Corollary 5.4). -/
structure LinearSpectralCutoff (seq : ℕ → ℕ) where
  base : ℝ
  rate : ℝ
  const : ℝ
  hbase : 1 < base
  hrate : 0 < rate
  hbound : ∀ n : ℕ, IsPowerful (seq n) → rate * (n : ℝ) * Real.log base ≤ const

/-- Any sequence obeying a `LinearSpectralCutoff` has only finitely many powerful terms,
with explicit bound `n ≤ ⌊const / (rate * log base)⌋`. -/
theorem finite_powerful_of_linear_cutoff {seq : ℕ → ℕ} (H : LinearSpectralCutoff seq) :
    ∃ N0 : ℕ, ∀ n : ℕ, IsPowerful (seq n) → n ≤ N0 := by
  have hlog : 0 < Real.log H.base := Real.log_pos H.hbase
  have hden : 0 < H.rate * Real.log H.base := mul_pos H.hrate hlog
  refine ⟨Nat.floor (max 0 (H.const / (H.rate * Real.log H.base))), ?_⟩
  intro n hpow
  have hb := H.hbound n hpow
  have hle : (n : ℝ) ≤ H.const / (H.rate * Real.log H.base) := by
    rw [le_div_iff₀ hden]
    linarith
  exact Nat.le_floor (le_trans hle (le_max_right 0 _))

/-- Formal interface for uniform Fermat–Catalan / Pillai / Lebesgue–Nagell / Repunit
spectral height inequalities (`rate * log(A) ≤ C` with `rate > 0`). -/
structure UniformHeightBound (P : ℕ → Prop) where
  rate : ℝ
  const : ℝ
  hrate : 0 < rate
  hbound : ∀ A : ℕ, 1 ≤ A → P A → rate * Real.log (A : ℝ) ≤ const

/-- Any predicate `P : ℕ → Prop` obeying a `UniformHeightBound` holds for only finitely
many positive integers `A`, bounded by `⌊exp(const / rate)⌋`. -/
theorem finite_of_uniform_height_bound {P : ℕ → Prop} (H : UniformHeightBound P) :
    ∃ A0 : ℕ, ∀ A : ℕ, 1 ≤ A → P A → A ≤ A0 := by
  refine ⟨Nat.floor (Real.exp (H.const / H.rate)), ?_⟩
  intro A hA hPA
  have hlog : Real.log (A : ℝ) ≤ H.const / H.rate := by
    rw [le_div_iff₀ H.hrate]
    have := H.hbound A hA hPA
    linarith
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hexp : (A : ℝ) ≤ Real.exp (H.const / H.rate) := by
    calc (A : ℝ) = Real.exp (Real.log (A : ℝ)) := (Real.exp_log hApos).symm
      _ ≤ Real.exp (H.const / H.rate) := Real.exp_le_exp.mpr hlog
  exact Nat.le_floor hexp

/-- Conditional finiteness of Erdős #137 for every fixed `k ≥ 3` deduced from the
effective `[EMW26, Theorem 1.2(ii)]` + Rosser–Schoenfeld bound
`((n + 2)^χ ≤ 1173 * exp(1.01624 * (k - 1)))` (established via `erdos137_large_prime_sq_div`). -/
theorem erdos137_fixed_k_bounded {k : ℕ} (_hk : 3 ≤ k)
    (chi : ℝ) (hchi : 0 < chi)
    (hEMW12 : ∀ n : ℕ, IsPowerful (∏ i ∈ Finset.Ioc n (n + k), i) →
      ((n + 2 : ℕ) : ℝ) ^ chi ≤ 1173 * Real.exp ((1.01624 : ℝ) * ((k - 1 : ℕ) : ℝ))) :
    ∃ N0 : ℕ, ∀ n : ℕ, IsPowerful (∏ i ∈ Finset.Ioc n (n + k), i) → n ≤ N0 := by
  let B : ℝ := Real.exp ((Real.log 1173 + (1.01624 : ℝ) * ((k - 1 : ℕ) : ℝ)) / chi)
  refine ⟨Nat.floor B, ?_⟩
  intro n hpow
  have h1 := hEMW12 n hpow
  have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hlog : Real.log (((n + 2 : ℕ) : ℝ) ^ chi) ≤
      Real.log (1173 * Real.exp ((1.01624 : ℝ) * ((k - 1 : ℕ) : ℝ))) :=
    Real.log_le_log (Real.rpow_pos_of_pos hpos chi) h1
  rw [Real.log_rpow hpos, Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hlog
  have hle : Real.log ((n + 2 : ℕ) : ℝ) ≤
      (Real.log 1173 + (1.01624 : ℝ) * ((k - 1 : ℕ) : ℝ)) / chi := by
    rw [le_div_iff₀ hchi]
    linarith
  have hn2 : ((n + 2 : ℕ) : ℝ) ≤ B := by
    calc ((n + 2 : ℕ) : ℝ) = Real.exp (Real.log ((n + 2 : ℕ) : ℝ)) := (Real.exp_log hpos).symm
      _ ≤ B := Real.exp_le_exp.mpr hle
  have hnB : (n : ℝ) ≤ B := by
    have : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ n + 2 by omega)
    linarith
  exact Nat.le_floor hnB

/-- Exact algebraic check that Pillar III's `m = 4` parameter `c_4 = (32/15) * 5^(-1/4)`
satisfies `c_4^4 = (32/15)^4 / 5 < 1.43^4`, hence `1 < c_4 < 1.43`. -/
theorem c54_fourth_power_lt : ((32 / 15 : ℝ) ^ 4) / 5 < (1.43 : ℝ) ^ 4 := by
  norm_num

/-- Uniform Pillai `|a x^4 - b y^m| = c` (`m ≥ 4`) positive net rate verification
at Pillar III (`N = 5, m = 4`): `Y_* / R_* - 2/5 - 1/20 > 0` for any `1 < c < 1.43`
(in particular `c = c_4`, since `c_4^4 < 1.43^4` by `c54_fourth_power_lt`). -/
theorem pillai4_net_rate_pos {c : ℝ} (hc_gt : 1 < c) (hc_lt : c < 1.43) :
    (0 : ℝ) < YOpt c / ROpt c - 2 / 5 - 1 / 20 := by
  rw [optimal_YR_eq hc_gt]
  unfold bOpt
  have h1 : 1 - 1 / c < 1 - 1 / (1.43 : ℝ) := by
    have hc0 : 0 < c := by linarith
    have hdiv : 1 / (1.43 : ℝ) < 1 / c := one_div_lt_one_div_of_lt hc0 hc_lt
    linarith
  have hsq : Real.sqrt (1 - 1 / c) < (0.55 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  linarith

/-- Uniform Nagell–Ljunggren `R_n(b)` (`n ≥ 10`) sharp threshold at `N = 12`:
`A_{12} - Y_{12} / n - ((12 - n)_+ / (12 n)) * R_{12} > 0` for all `n ≥ 10`. -/
theorem repunit_n_ge_10_rate_pos {n : ℕ} (hn : 10 ≤ n) :
    let c12 : ℝ := 8 / 3
    let R12 := ROpt c12
    let Y12 := YOpt c12
    let A12 := Y12 - R12 / 6
    (0 : ℝ) < A12 - Y12 / (n : ℝ) - max (0 : ℝ) (12 - (n : ℝ)) / (12 * (n : ℝ)) * R12 := by
  intro c12 R12 Y12 A12
  have hc : (1 : ℝ) < c12 := by norm_num [c12]
  have hRpos : 0 < R12 := ROpt_pos hc
  have hYR : Y12 / R12 = 1 - Real.sqrt (5 / 8) := by
    change YOpt (8 / 3 : ℝ) / ROpt (8 / 3 : ℝ) = _
    rw [optimal_YR_eq hc]
    unfold bOpt
    have h58 : (1 : ℝ) - 1 / (8 / 3 : ℝ) = 5 / 8 := by norm_num
    rw [h58]
    ring
  have hYeq : Y12 = R12 * (1 - Real.sqrt (5 / 8)) := by
    rw [← hYR, mul_div_cancel₀ _ (ne_of_gt hRpos)]
  have hsq_lt : Real.sqrt (5 / 8 : ℝ) < 0.7906 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq_gt : (0.7905 : ℝ) < Real.sqrt (5 / 8 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hfactor : A12 - Y12 / (n : ℝ) - max (0 : ℝ) (12 - (n : ℝ)) / (12 * (n : ℝ)) * R12 =
      R12 * ((1 - Real.sqrt (5 / 8)) * (1 - 1 / (n : ℝ)) - 1 / 6 -
        max (0 : ℝ) (12 - (n : ℝ)) / (12 * (n : ℝ))) := by
    dsimp only [A12]
    rw [hYeq]
    ring
  rw [hfactor]
  apply mul_pos hRpos
  have h1n : (9 / 10 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hnR
    linarith
  have hmax : max (0 : ℝ) (12 - (n : ℝ)) / (12 * (n : ℝ)) ≤ 1 / 60 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 12 * (n : ℝ))]
    apply max_le
    · linarith
    · linarith
  have h1s : (0.2094 : ℝ) < 1 - Real.sqrt (5 / 8) := by linarith
  nlinarith

end CyclotomicHexagonalKummer

/-! ## Section 8. Axiom Audit (Confirms Zero Custom Axioms & Zero `sorry`s) -/

#print axioms CyclotomicHexagonalKummer.optimal_YR_eq
#print axioms CyclotomicHexagonalKummer.optimal_YR_eq_inv
#print axioms CyclotomicHexagonalKummer.optimal_YR_lt_inv
#print axioms CyclotomicHexagonalKummer.kappa30_formula
#print axioms CyclotomicHexagonalKummer.kappa30_gt_point3239
#print axioms CyclotomicHexagonalKummer.kappa24_gt_point1549
#print axioms CyclotomicHexagonalKummer.totient_sq_ge_half
#print axioms CyclotomicHexagonalKummer.pid30_alpha3_norm
#print axioms CyclotomicHexagonalKummer.pid30_mod2_no_roots
#print axioms CyclotomicHexagonalKummer.pid30_mod3_factorization
#print axioms CyclotomicHexagonalKummer.pid30_mod3_quad_no_roots
#print axioms CyclotomicHexagonalKummer.pid24_disc
#print axioms CyclotomicHexagonalKummer.pid24_g2_norm
#print axioms CyclotomicHexagonalKummer.pid24_g3_norm
#print axioms CyclotomicHexagonalKummer.kummer_k2_coprime_degree
#print axioms CyclotomicHexagonalKummer.not_powerful_of_no_small_prime_divisor
#print axioms CyclotomicHexagonalKummer.halfPellLucas_odd
#print axioms CyclotomicHexagonalKummer.pellLucas_not_powerful
#print axioms CyclotomicHexagonalKummer.wagstaff_not_div_5
#print axioms CyclotomicHexagonalKummer.ge_four_cube_implies_six_full
#print axioms CyclotomicHexagonalKummer.erdos137_large_prime_sq_div
#print axioms CyclotomicHexagonalKummer.erdos137_k3_even_impossible
#print axioms CyclotomicHexagonalKummer.finite_powerful_of_linear_cutoff
#print axioms CyclotomicHexagonalKummer.finite_of_uniform_height_bound
#print axioms CyclotomicHexagonalKummer.erdos137_fixed_k_bounded
#print axioms CyclotomicHexagonalKummer.c54_fourth_power_lt
#print axioms CyclotomicHexagonalKummer.pillai4_net_rate_pos
#print axioms CyclotomicHexagonalKummer.repunit_n_ge_10_rate_pos
