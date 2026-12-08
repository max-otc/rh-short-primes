/-
Copyright (c) 2026 CRX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TauCeti.NumberTheory.LSeries.RiemannZeta.FirstRieszSum
public import RHShortPrimes.ZeroSums
public import RHShortPrimes.PrimeSide

/-!
# Primes in short intervals under the Riemann hypothesis

With `R` the first Riesz remainder of zeta, the cutoff comparison of `PrimeSide` gives
`ψ(x) ≤ x + h + x |R(x + h) - R(x)| / h + |R(x)|` and the matching lower bound for `ψ(y + h)`.
Under the Riemann hypothesis, `ZeroSums` bounds these terms with `h = √x`, so
`ψ(x + H) - ψ(x) ≥ H - 2 √x - E √x (log x)²` for `2 √x ≤ H ≤ x`. With `H = C √x (log x)²` and
`ψ - θ = O(√x)` this leaves a prime in `(x, x + H]`.
-/

@[expose] public section

open Real Finset Filter TauCeti

namespace RHShortPrimes

/-- The real part of the first Riesz remainder of zeta:
`∑_{n ≤ y} Λ(n) (y / n - 1) + (1 + γ) y - y log y`. -/
noncomputable def remainder (y : ℝ) : ℝ :=
  ((1 : PrimitiveDirichletCharacter).rieszRemainder y).re

theorem remainder_eq (y : ℝ) :
    remainder y = rieszSumReal y + y * (1 + Real.eulerMascheroniConstant) - y * Real.log y := by
  have hI : Icc 1 ⌊y⌋₊ = Ioc 0 ⌊y⌋₊ := by rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  have h : (1 : PrimitiveDirichletCharacter).rieszRemainder y =
      ((rieszSumReal y + y * (1 + Real.eulerMascheroniConstant) - y * Real.log y : ℝ) : ℂ) := by
    rw [PrimitiveDirichletCharacter.rieszRemainder_one, rieszSum_def, hI, rieszSumReal]
    push_cast
    ring
  rw [remainder, h, Complex.ofReal_re]

theorem mul_rieszSumReal_sub_eq (y y' : ℝ) :
    y * rieszSumReal y' - y' * rieszSumReal y =
      y * remainder y' - y' * remainder y + y * y' * (Real.log y' - Real.log y) := by
  rw [remainder_eq, remainder_eq]
  ring

/-- Upper bound: `ψ(x) h ≤ (x + h) h + x |R(x + h) - R(x)| + h |R(x)|`. -/
theorem psi_mul_le {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    Chebyshev.psi x * h ≤
      (x + h) * h + x * |remainder (x + h) - remainder x| + h * |remainder x| := by
  have h1 := (psi_mul_sub_le_and hx (by linarith : x ≤ x + h)).1
  rw [mul_rieszSumReal_sub_eq, add_sub_cancel_left] at h1
  have hlog : Real.log (x + h) - Real.log x ≤ h / x := by
    have := Real.log_le_sub_one_of_pos (show 0 < (x + h) / x by positivity)
    rw [Real.log_div (by positivity) hx.ne'] at this
    have e : (x + h) / x - 1 = h / x := by field_simp; ring
    linarith
  have hl2 : x * (x + h) * (Real.log (x + h) - Real.log x) ≤ (x + h) * h := by
    calc x * (x + h) * (Real.log (x + h) - Real.log x) ≤ x * (x + h) * (h / x) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (x + h) * h := by field_simp
  have a1 : x * (remainder (x + h) - remainder x) ≤ x * |remainder (x + h) - remainder x| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hx.le
  have a2 : h * (-|remainder x|) ≤ h * remainder x :=
    mul_le_mul_of_nonneg_left (neg_abs_le _) hh.le
  nlinarith

/-- Lower bound: `y h - y |R(y + h) - R(y)| - h |R(y)| ≤ ψ(y + h) h`. -/
theorem mul_le_psi_mul {y h : ℝ} (hy : 0 < y) (hh : 0 < h) :
    y * h - y * |remainder (y + h) - remainder y| - h * |remainder y| ≤
      Chebyshev.psi (y + h) * h := by
  have h1 := (psi_mul_sub_le_and hy (by linarith : y ≤ y + h)).2
  rw [mul_rieszSumReal_sub_eq, add_sub_cancel_left] at h1
  have hlog : h / (y + h) ≤ Real.log (y + h) - Real.log y := by
    have := Real.log_le_sub_one_of_pos (show 0 < y / (y + h) by positivity)
    rw [Real.log_div hy.ne' (by positivity)] at this
    have e : y / (y + h) - 1 = -(h / (y + h)) := by field_simp; ring
    linarith
  have hl2 : y * h ≤ y * (y + h) * (Real.log (y + h) - Real.log y) := by
    calc y * h = y * (y + h) * (h / (y + h)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  have a1 : y * (-|remainder (y + h) - remainder y|) ≤ y * (remainder (y + h) - remainder y) :=
    mul_le_mul_of_nonneg_left (neg_abs_le _) hy.le
  have a2 : h * remainder y ≤ h * |remainder y| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hh.le
  nlinarith

/-- **Von Koch-type increment bound.** Under the Riemann hypothesis there is `E` with
`ψ(x + H) - ψ(x) ≥ H - 2 √x - E √x (log x)²` for `x ≥ 900` and `2 √x ≤ H ≤ x`. -/
theorem exists_psi_add_sub_psi_ge (hRH : RiemannHypothesis) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ x H : ℝ, 900 ≤ x → 2 * Real.sqrt x ≤ H → H ≤ x →
      H - 2 * Real.sqrt x - E * Real.sqrt x * Real.log x ^ 2 ≤
        Chebyshev.psi (x + H) - Chebyshev.psi x := by
  obtain ⟨K, K', hK, hK', hΔ⟩ := exists_abs_re_rieszRemainder_sub_le hRH
  obtain ⟨CR, hCR, hR⟩ := exists_abs_re_rieszRemainder_le hRH
  refine ⟨3 * (K + K' + CR), by positivity, fun x H hx hH1 hH2 ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  obtain ⟨s, hs_def⟩ : ∃ s, s = Real.sqrt x := ⟨_, rfl⟩
  rw [← hs_def] at hH1 ⊢
  have hss : s * s = x := by rw [hs_def]; exact Real.mul_self_sqrt hx0.le
  have hs30 : 30 ≤ s := by
    rw [hs_def, show (30 : ℝ) = Real.sqrt 900 by
      rw [show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hs0 : 0 < s := by linarith
  have hsx : s ≤ x := by nlinarith
  have hlogx : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ x by
      have := Real.exp_one_lt_d9; linarith)
    rwa [Real.log_exp] at this
  obtain ⟨L, hL_def⟩ : ∃ L, L = Real.log x ^ 2 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL_def]; nlinarith
  have hL0 : 0 ≤ L := by linarith
  -- the logarithms in the increment bound are at most `log x`
  have hlog : ∀ z, 0 < z → z ≤ 2 * x → Real.log (12 * z / s + 2) ^ 2 ≤ L := by
    intro z hz0 hz
    rw [hL_def]
    have h12 : 0 ≤ 12 * z / s := by positivity
    have hle : 12 * z / s ≤ 24 * s := by
      rw [div_le_iff₀ hs0]; nlinarith
    have hle2 : 12 * z / s + 2 ≤ x := by nlinarith
    exact pow_le_pow_left₀ (Real.log_nonneg (by linarith))
      (Real.log_le_log (by linarith) hle2) 2
  -- upper bound at `x`
  have hA := psi_mul_le hx0 hs0
  have hΔx : |remainder (x + s) - remainder x| ≤ K * L + K' := by
    have := hΔ x s (by linarith) hs0 hsx
    rw [← hs_def, div_self hs0.ne', mul_one] at this
    exact this.trans (add_le_add (mul_le_mul_of_nonneg_left (hlog x hx0 (by linarith)) hK) le_rfl)
  have hrx : |remainder x| ≤ CR * s := by
    have := hR x (by linarith)
    rwa [← hs_def] at this
  have u1 : x * |remainder (x + s) - remainder x| ≤ x * (K * L + K') :=
    mul_le_mul_of_nonneg_left hΔx hx0.le
  have u2 : s * |remainder x| ≤ s * (CR * s) := mul_le_mul_of_nonneg_left hrx hs0.le
  -- lower bound at `y = x + H - s`
  obtain ⟨y, hy_def⟩ : ∃ y, y = x + H - s := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy_def]; linarith
  have hy1 : 1 ≤ y := by rw [hy_def]; linarith
  have hy2 : y ≤ 2 * x := by rw [hy_def]; linarith
  have hsy : s ≤ y := by rw [hy_def]; linarith
  have hB := mul_le_psi_mul hy0 hs0
  have hys : y + s = x + H := by rw [hy_def]; ring
  rw [hys] at hB
  obtain ⟨q, hq_def⟩ : ∃ q, q = Real.sqrt y := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq_def]; exact Real.sqrt_pos.2 hy0
  have hqq : q * q = y := by rw [hq_def]; exact Real.mul_self_sqrt hy0.le
  have hq2 : q ≤ 2 * s := by
    rw [hq_def, show 2 * s = Real.sqrt (4 * x) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), hs_def]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hΔy : |remainder (x + H) - remainder y| ≤ K * (s / q) * L + K' := by
    have := hΔ y s hy1 hs0 hsy
    rw [hys, ← hq_def] at this
    exact this.trans (add_le_add (mul_le_mul_of_nonneg_left (hlog y hy0 hy2)
      (mul_nonneg hK (by positivity))) le_rfl)
  have hry : |remainder y| ≤ CR * (2 * s) := by
    have := hR y hy1
    rw [← hq_def] at this
    exact this.trans (mul_le_mul_of_nonneg_left hq2 hCR)
  have l1 : y * |remainder (x + H) - remainder y| ≤ 2 * K * L * x + 2 * K' * x := by
    have hdiv : y * (s / q) = s * q := by
      rw [mul_div_assoc', div_eq_iff hq0.ne', mul_assoc, hqq]
      ring
    calc y * |remainder (x + H) - remainder y| ≤ y * (K * (s / q) * L + K') :=
          mul_le_mul_of_nonneg_left hΔy hy0.le
      _ = K * L * (y * (s / q)) + K' * y := by ring
      _ = K * L * (s * q) + K' * y := by rw [hdiv]
      _ ≤ K * L * (s * (2 * s)) + K' * (2 * x) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq2 hs0.le)
            (mul_nonneg hK hL0)) (mul_le_mul_of_nonneg_left hy2 hK')
      _ = 2 * K * L * x + 2 * K' * x := by linear_combination (2 * K * L) * hss
  have l2 : s * |remainder y| ≤ s * (CR * (2 * s)) := mul_le_mul_of_nonneg_left hry hs0.le
  have f2 : K' * x ≤ K' * L * x :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK' hL1) hx0.le
  have f3 : CR * x ≤ CR * L * x :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCR hL1) hx0.le
  have f5 : CR * (s * s) = CR * x := by rw [hss]
  have f6 : 3 * (K + K' + CR) * L * (s * s) = 3 * (K + K' + CR) * L * x := by rw [hss]
  have hfin : (H - 2 * s - 3 * (K + K' + CR) * s * L) * s ≤
      (Chebyshev.psi (x + H) - Chebyshev.psi x) * s := by
    have hys2 : y * s = x * s + H * s - s * s := by rw [hy_def]; ring
    linarith [hA, u1, u2, hB, l1, l2, f2, f3, f5, f6, hss, hys2]
  rw [← hL_def]
  exact le_of_mul_le_mul_right hfin hs0

/-- **Primes in short intervals under the Riemann hypothesis.** There is `C > 0` such that for all
large real `x` the interval `(x, x + C √x (log x)²]` contains a prime. -/
theorem exists_prime_short_interval (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧
      (p : ℝ) ≤ x + C * Real.sqrt x * Real.log x ^ 2 := by
  obtain ⟨E, hE, hψ⟩ := exists_psi_add_sub_psi_ge hRH
  obtain ⟨C₁, hC₁⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨C, hC⟩ : ∃ C, C = E + 2 * |C₁| + 3 := ⟨_, rfl⟩
  have hC3 : 3 ≤ C := by rw [hC]; have := abs_nonneg C₁; linarith
  have hCpos : 0 < C := by linarith
  refine ⟨C, hCpos, ?_⟩
  have hsmall : ∀ᶠ x : ℝ in atTop, C * Real.sqrt x * Real.log x ^ 2 ≤ x := by
    have hlo := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (c := 1 / C) (by positivity)
    filter_upwards [hlo, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.sqrt_nonneg x)] at hx
    have hsq := Real.mul_self_sqrt hx0
    calc C * Real.sqrt x * Real.log x ^ 2 ≤ C * Real.sqrt x * (1 / C * Real.sqrt x) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = Real.sqrt x * Real.sqrt x := by field_simp
      _ = x := hsq
  filter_upwards [hsmall, eventually_ge_atTop (900 : ℝ)] with x hsm hx
  obtain ⟨H, hH⟩ : ∃ H, H = C * Real.sqrt x * Real.log x ^ 2 := ⟨_, rfl⟩
  rw [← hH] at hsm ⊢
  have hx0 : 0 < x := by linarith
  have hlogx : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ x by
      have := Real.exp_one_lt_d9; linarith)
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ Real.log x ^ 2 := by nlinarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hH1 : 2 * Real.sqrt x ≤ H := by
    have : 3 * Real.sqrt x * 1 ≤ C * Real.sqrt x * Real.log x ^ 2 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hC3 hsx.le) hL1 zero_le_one
      positivity
    rw [hH]
    linarith
  have hdiff := hψ x H hx hH1 hsm
  have hθ1 := hC₁ (x + H)
  have hθ2 := Chebyshev.theta_le_psi x
  have hsq2 : Real.sqrt (x + H) ≤ 2 * Real.sqrt x := by
    rw [show 2 * Real.sqrt x = Real.sqrt (4 * x) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hC1abs : C₁ * Real.sqrt (x + H) ≤ |C₁| * (2 * Real.sqrt x) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsq2 (abs_nonneg _))
  have h3 : (2 * |C₁| + 3) * Real.sqrt x ≤ (2 * |C₁| + 3) * Real.sqrt x * Real.log x ^ 2 :=
    le_mul_of_one_le_right (by positivity) hL1
  have hHe : H - 2 * Real.sqrt x - E * Real.sqrt x * Real.log x ^ 2 =
      (2 * |C₁| + 3) * Real.sqrt x * Real.log x ^ 2 - 2 * Real.sqrt x := by
    rw [hH, hC]; ring
  have hpos : 0 < Chebyshev.theta (x + H) - Chebyshev.theta x := by
    nlinarith
  have hsplit : Chebyshev.theta (x + H) = Chebyshev.theta x +
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, (if n.Prime then Real.log n else 0) := by
    simp only [Chebyshev.theta, sum_filter]
    exact (sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_le_floor (by linarith))).symm
  rw [hsplit, add_sub_cancel_left] at hpos
  obtain ⟨n, hn, hne⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hp : n.Prime := by
    by_contra h
    exact hne (ite_eq_right h)
  obtain ⟨h1, h2⟩ := mem_Ioc.1 hn
  exact ⟨n, hp, (Nat.floor_lt hx0.le).1 h1, (Nat.le_floor_iff (by linarith)).1 h2⟩

/-- **Primes in short intervals under the Riemann hypothesis**, for natural `x`: there is `C > 0`
such that for all large `x` some prime `p` satisfies `x ≤ p ≤ x + C √x (log x)²`. -/
theorem exists_prime_short_interval_nat (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ x ≤ p ∧
      (p : ℝ) ≤ x + C * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_prime_short_interval hRH
  refine ⟨C, hC, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with x hx
  obtain ⟨p, hp, h1, h2⟩ := hx
  exact ⟨p, hp, (by exact_mod_cast h1 : x < p).le, h2⟩

end RHShortPrimes
