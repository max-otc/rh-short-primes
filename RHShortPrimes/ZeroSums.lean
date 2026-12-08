/-
Copyright (c) 2026 CRX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TauCeti.NumberTheory.LSeries.RiemannZeta.FirstRieszSum
public import TauCeti.NumberTheory.LSeries.RiemannZeta.ZeroSum
public import TauCeti.NumberTheory.LFunctions.Zeros.Counting.CappedReciprocal
public import RHShortPrimes.RealSums
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis

/-!
# Increments of the first Riesz remainder under the Riemann hypothesis

Tau Ceti's first Riesz explicit formula writes the remainder `R(y)` of
`∑_{n ≤ y} Λ(n) (y / n - 1)` as `∑_ρ m_ρ y^ρ / (ρ (1 - ρ))` plus a gamma correction and a
constant. Under the Riemann hypothesis each zero term of `R(y + h) - R(y)` is at most
`m_ρ min ((h / √y) / ‖ρ‖, 3 √y / ‖ρ‖²)`, and the zero counts in unit height bands
(`O(log T)` each) give `|R(y + h) - R(y)| ≪ (h / √y) log (12 y / h + 2)² + 1`.
-/

@[expose] public section

open Real Finset TauCeti TauCeti.LFunctions

namespace RHShortPrimes

/-- The zero multiplicities in the absolute-height band `k ≤ |Im ρ| < k + 1` of any finite set
sum to at most `2 C log (k + 2)`. -/
theorem exists_band_le : ∃ C > (0 : ℝ), ∀ (S : Finset ℂ) (k : ℕ),
    ∑ ρ ∈ S with ⌊|ρ.im|⌋₊ = k, (zetaZeroMult ρ : ℝ) ≤ 2 * C * Real.log ((k : ℝ) + 2) := by
  obtain ⟨C, hC, hband⟩ := exists_sum_zetaZeroMult_le_of_abs_im_sub_le
  refine ⟨C, hC, fun S k ↦ ?_⟩
  have h := sum_filter_floor_abs_im_eq_le_of_band_le (fun ρ ↦ (zetaZeroMult ρ : ℝ)) (S := S)
    (k := k) (B := fun t ↦ C * Real.log (|t| + 2)) (fun t _ V _ hV ↦ hband t V hV)
  simp only [abs_neg, Nat.abs_cast] at h
  linarith

/-- **Zero sum with a two-regime weight.** Under the Riemann hypothesis, for `0 < u ≤ v` and every
finite set `S`, `∑_{ρ ∈ S} m_ρ min (u / ‖ρ‖, v / ‖ρ‖²) ≤ K u log (4 v / u + 2)²`. -/
theorem exists_sum_zetaZeroMult_min_le (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : ℝ, 0 < u → u ≤ v → ∀ S : Finset ℂ,
      ∑ ρ ∈ S, (zetaZeroMult ρ : ℝ) * min (u / ‖ρ‖) (v / ‖ρ‖ ^ 2) ≤
        K * u * Real.log (4 * v / u + 2) ^ 2 := by
  obtain ⟨C, hC, hband⟩ := exists_band_le
  have hre := riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero.1 hRH
  refine ⟨8 * C * 14, by positivity, fun u v hu huv S ↦ ?_⟩
  have hv : 0 < v := hu.trans_le huv
  let φ : ℕ → ℝ := fun j ↦ min (u / ((j : ℝ) + 1)) (4 * v / ((j : ℝ) + 1) ^ 2)
  have hφ : ∀ j, 0 ≤ φ j := fun j ↦ le_min (by positivity) (by positivity)
  have hterm : ∀ ρ ∈ S, (zetaZeroMult ρ : ℝ) * min (u / ‖ρ‖) (v / ‖ρ‖ ^ 2) ≤
      (zetaZeroMult ρ : ℝ) * (4 * φ ⌊|ρ.im|⌋₊) := by
    intro ρ _
    by_cases hm : zetaZeroMult ρ = 0
    · simp [hm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hr : ρ.re = 1 / 2 := hre ρ hm
    have hk : (⌊|ρ.im|⌋₊ : ℝ) ≤ ‖ρ‖ :=
      (Nat.floor_le (abs_nonneg _)).trans (Complex.abs_im_le_norm ρ)
    have hhalf : 1 / 2 ≤ ‖ρ‖ := by
      have := Complex.abs_re_le_norm ρ
      rwa [hr, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    have hlow : ((⌊|ρ.im|⌋₊ : ℝ) + 1) / 4 ≤ ‖ρ‖ := by linarith
    simp only [φ]
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
    apply min_le_min
    · calc u / ‖ρ‖ ≤ u / (((⌊|ρ.im|⌋₊ : ℝ) + 1) / 4) :=
            div_le_div_of_nonneg_left hu.le (by positivity) hlow
        _ = 4 * (u / ((⌊|ρ.im|⌋₊ : ℝ) + 1)) := by field_simp
    · calc v / ‖ρ‖ ^ 2 ≤ v / ((((⌊|ρ.im|⌋₊ : ℝ) + 1) / 4) ^ 2) :=
            div_le_div_of_nonneg_left hv.le (by positivity)
              (pow_le_pow_left₀ (by positivity) hlow 2)
        _ = 4 * (4 * v / ((⌊|ρ.im|⌋₊ : ℝ) + 1) ^ 2) := by field_simp
  have hmaps : ∀ ρ ∈ S, ⌊|ρ.im|⌋₊ ∈ range (S.sup (fun ρ : ℂ ↦ ⌊|ρ.im|⌋₊) + 1) := fun ρ hρ ↦
    mem_range.2 (Nat.lt_succ_of_le (le_sup (f := fun ρ : ℂ ↦ ⌊|ρ.im|⌋₊) hρ))
  calc ∑ ρ ∈ S, (zetaZeroMult ρ : ℝ) * min (u / ‖ρ‖) (v / ‖ρ‖ ^ 2)
      ≤ ∑ ρ ∈ S, (zetaZeroMult ρ : ℝ) * (4 * φ ⌊|ρ.im|⌋₊) := sum_le_sum hterm
    _ = ∑ j ∈ range (S.sup (fun ρ : ℂ ↦ ⌊|ρ.im|⌋₊) + 1),
          ∑ ρ ∈ S with ⌊|ρ.im|⌋₊ = j, (zetaZeroMult ρ : ℝ) * (4 * φ ⌊|ρ.im|⌋₊) :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ j ∈ range (S.sup (fun ρ : ℂ ↦ ⌊|ρ.im|⌋₊) + 1),
          (∑ ρ ∈ S with ⌊|ρ.im|⌋₊ = j, (zetaZeroMult ρ : ℝ)) * (4 * φ j) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_mul]
        refine sum_congr rfl fun ρ hρ ↦ ?_
        rw [(mem_filter.1 hρ).2]
    _ ≤ ∑ j ∈ range (S.sup (fun ρ : ℂ ↦ ⌊|ρ.im|⌋₊) + 1),
          (2 * C * Real.log ((j : ℝ) + 2)) * (4 * φ j) :=
        sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hband S j) (by have := hφ j; positivity)
    _ = 8 * C * ∑ j ∈ range (S.sup (fun ρ : ℂ ↦ ⌊|ρ.im|⌋₊) + 1),
          Real.log ((j : ℝ) + 2) * φ j := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
    _ ≤ 8 * C * (14 * u * Real.log (4 * v / u + 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_log_mul_min_le hu (by linarith) _) (by positivity)
    _ = 8 * C * 14 * u * Real.log (4 * v / u + 2) ^ 2 := by ring

/-- On the critical line, `‖(y + h)^ρ - y^ρ‖ ≤ ‖ρ‖ h / √y` (mean value theorem). -/
theorem norm_cpow_add_sub_cpow_le_mul {ρ : ℂ} (hρ : ρ.re = 1 / 2) {y h : ℝ} (hy : 0 < y)
    (hh : 0 ≤ h) :
    ‖((y + h : ℝ) : ℂ) ^ ρ - (y : ℂ) ^ ρ‖ ≤ ‖ρ‖ * (Real.sqrt y)⁻¹ * h := by
  have hderiv : ∀ t ∈ Set.Icc y (y + h), HasDerivWithinAt (fun t : ℝ ↦ (t : ℂ) ^ ρ)
      (ρ * (t : ℂ) ^ (ρ - 1)) (Set.Icc y (y + h)) t := by
    intro t ht
    have ht0 : 0 < t := hy.trans_le ht.1
    exact ((Complex.hasStrictDerivAt_cpow_const
      (Complex.ofReal_mem_slitPlane.2 ht0)).hasDerivAt.comp_ofReal).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico y (y + h), ‖ρ * (t : ℂ) ^ (ρ - 1)‖ ≤ ‖ρ‖ * (Real.sqrt y)⁻¹ := by
    intro t ht
    have ht0 : 0 < t := hy.trans_le ht.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (ρ - 1).re = -(1 / 2) := by
      rw [Complex.sub_re, Complex.one_re, hρ]; norm_num
    rw [hre, Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
    gcongr
    exact ht.1
  have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (y + h)
    ⟨by linarith, le_rfl⟩
  simpa only [add_sub_cancel_left] using this

/-- On the critical line and for `h ≤ y`, `‖(y + h)^ρ - y^ρ‖ ≤ 3 √y`. -/
theorem norm_cpow_add_sub_cpow_le_three_sqrt {ρ : ℂ} (hρ : ρ.re = 1 / 2) {y h : ℝ}
    (hy : 0 < y) (hh : 0 ≤ h) (hhy : h ≤ y) :
    ‖((y + h : ℝ) : ℂ) ^ ρ - (y : ℂ) ^ ρ‖ ≤ 3 * Real.sqrt y := by
  have hyh : 0 < y + h := by linarith
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hyh, Complex.norm_cpow_eq_rpow_re_of_pos hy, hρ,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have h4 : Real.sqrt (y + h) ≤ 2 * Real.sqrt y := by
    rw [show (2 : ℝ) * Real.sqrt y = Real.sqrt (4 * y) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

/-- One term of the increment of the zero series, on the critical line. -/
theorem norm_zeroTerm_le {ρ : ℂ} (hρ : ρ.re = 1 / 2) (m : ℕ) {y h : ℝ} (hy : 0 < y)
    (hh : 0 ≤ h) (hhy : h ≤ y) :
    ‖(m : ℂ) / (ρ * (1 - ρ)) * (((y + h : ℝ) : ℂ) ^ ρ - (y : ℂ) ^ ρ)‖ ≤
      (m : ℝ) * min ((h / Real.sqrt y) / ‖ρ‖) ((3 * Real.sqrt y) / ‖ρ‖ ^ 2) := by
  have hρ0 : ρ ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hρ
    norm_num at hρ
  have hnorm : ‖ρ * (1 - ρ)‖ = ‖ρ‖ ^ 2 := by
    have hc : 1 - ρ = (starRingEnd ℂ) ρ := by
      apply Complex.ext <;> simp [hρ]
      norm_num
    rw [norm_mul, hc, Complex.norm_conj, sq]
  have hpos : 0 < ‖ρ‖ := norm_pos_iff.2 hρ0
  have hsq : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  rw [norm_mul, norm_div, hnorm, Complex.norm_natCast, div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  apply le_min
  · rw [div_le_div_iff₀ (by positivity) hpos]
    have := norm_cpow_add_sub_cpow_le_mul hρ hy hh
    calc ‖((y + h : ℝ) : ℂ) ^ ρ - (y : ℂ) ^ ρ‖ * ‖ρ‖
        ≤ (‖ρ‖ * (Real.sqrt y)⁻¹ * h) * ‖ρ‖ := by gcongr
      _ = h / Real.sqrt y * ‖ρ‖ ^ 2 := by field_simp
  · gcongr
    exact norm_cpow_add_sub_cpow_le_three_sqrt hρ hy hh hhy

/-- **Increment of the zero series.** Under the Riemann hypothesis, for `1 ≤ y` and `0 < h ≤ y`,
`‖Z(y + h) - Z(y)‖ ≤ K (h / √y) log (12 y / h + 2)²`. -/
theorem exists_norm_rieszZeroSeries_sub_le (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y h : ℝ, 1 ≤ y → 0 < h → h ≤ y →
      ‖rieszZeroSeries zetaEntireCompletion (y + h) - rieszZeroSeries zetaEntireCompletion y‖ ≤
        K * (h / Real.sqrt y) * Real.log (12 * y / h + 2) ^ 2 := by
  obtain ⟨K, hK, hsum⟩ := exists_sum_zetaZeroMult_min_le hRH
  have hre := riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero.1 hRH
  refine ⟨K, hK, fun y h hy hh hhy ↦ ?_⟩
  have hy0 : 0 < y := by linarith
  have hsq : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
  have hσ : ∀ ρ, zetaEntireCompletion ρ = 0 → ρ.re ≤ 1 := fun ρ hρ ↦
    (re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ).2.le
  have hs1 := orderLE_zetaEntireCompletion.summable_norm_rieszZeroSeries
    differentiable_zetaEntireCompletion (by norm_num) hσ (y := y + h) (by linarith)
  have hs2 := orderLE_zetaEntireCompletion.summable_norm_rieszZeroSeries
    differentiable_zetaEntireCompletion (by norm_num) hσ (y := y) hy
  have hcoef : ∀ ρ : ℂ,
      (((MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ).toNat : ℕ) : ℂ) =
        (zetaZeroMult ρ : ℂ) := fun ρ ↦ by
    rw [zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion]
  rw [rieszZeroSeries_def, rieszZeroSeries_def]
  simp only [hcoef] at hs1 hs2 ⊢
  rw [← hs1.of_norm.tsum_sub hs2.of_norm]
  have hn := (hs1.add hs2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _)
  refine (norm_tsum_le_tsum_norm hn).trans
    (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun T ↦ ?_)
  have hu : 0 < h / Real.sqrt y := by positivity
  have huv : h / Real.sqrt y ≤ 3 * Real.sqrt y := by
    rw [div_le_iff₀ hsq]
    have := Real.mul_self_sqrt hy0.le
    nlinarith
  have hratio : 4 * (3 * Real.sqrt y) / (h / Real.sqrt y) = 12 * y / h := by
    rw [div_div_eq_mul_div]
    have := Real.mul_self_sqrt hy0.le
    calc 4 * (3 * Real.sqrt y) * Real.sqrt y / h = 12 * (Real.sqrt y * Real.sqrt y) / h := by ring
      _ = 12 * y / h := by rw [this]
  calc _ ≤ ∑ ρ ∈ T, (zetaZeroMult (ρ : ℂ) : ℝ) *
          min ((h / Real.sqrt y) / ‖(ρ : ℂ)‖) ((3 * Real.sqrt y) / ‖(ρ : ℂ)‖ ^ 2) := by
        refine sum_le_sum fun ρ _ ↦ ?_
        rw [← mul_sub]
        by_cases hm : zetaZeroMult (ρ : ℂ) = 0
        · simp [hm]
        exact norm_zeroTerm_le (hre _ hm) _ hy0 hh.le hhy
    _ = ∑ z ∈ T.map (Function.Embedding.subtype _), (zetaZeroMult z : ℝ) *
          min ((h / Real.sqrt y) / ‖z‖) ((3 * Real.sqrt y) / ‖z‖ ^ 2) := by
        rw [sum_map]
        rfl
    _ ≤ K * (h / Real.sqrt y) * Real.log (4 * (3 * Real.sqrt y) / (h / Real.sqrt y) + 2) ^ 2 :=
        hsum _ _ hu huv _
    _ = K * (h / Real.sqrt y) * Real.log (12 * y / h + 2) ^ 2 := by rw [hratio]

/-- **Increment of the first Riesz remainder.** Under the Riemann hypothesis, for `1 ≤ y` and
`0 < h ≤ y`, `|R(y + h) - R(y)| ≤ K (h / √y) log (12 y / h + 2)² + K'`. -/
theorem exists_abs_re_rieszRemainder_sub_le (hRH : RiemannHypothesis) :
    ∃ K K' : ℝ, 0 ≤ K ∧ 0 ≤ K' ∧ ∀ y h : ℝ, 1 ≤ y → 0 < h → h ≤ y →
      |((1 : PrimitiveDirichletCharacter).rieszRemainder (y + h)).re -
          ((1 : PrimitiveDirichletCharacter).rieszRemainder y).re| ≤
        K * (h / Real.sqrt y) * Real.log (12 * y / h + 2) ^ 2 + K' := by
  obtain ⟨K, hK, hZ⟩ := exists_norm_rieszZeroSeries_sub_le hRH
  obtain ⟨D, hD⟩ := exists_norm_rieszGammaCorrection_le (a := 2) (d := 2) (by norm_num)
    (by norm_num)
  have hD0 : 0 ≤ D := by
    have := hD 1 le_rfl
    rw [Real.one_rpow, mul_one] at this
    exact (norm_nonneg _).trans this
  have hG : ∀ z ≥ (1 : ℝ), ‖rieszGammaCorrection 2 2 z‖ ≤ D := fun z hz ↦ (hD z hz).trans
    (mul_le_of_le_one_right hD0 (Real.rpow_le_one_of_one_le_of_nonpos hz (by norm_num)))
  refine ⟨K, 2 * D, hK, by positivity, fun y h hy hh hhy ↦ ?_⟩
  have hyh : 1 ≤ y + h := by linarith
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [PrimitiveDirichletCharacter.rieszRemainder_one_eq_riemannZetaRieszZeroSide hyh,
    PrimitiveDirichletCharacter.rieszRemainder_one_eq_riemannZetaRieszZeroSide hy,
    riemannZetaRieszZeroSide_def, riemannZetaRieszZeroSide_def]
  have e : ∀ a b c a' b' : ℂ, (a + b + c) - (a' + b' + c) = (a - a') + (b - b') := by
    intros; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (hZ y h hy hh hhy) ?_)
  exact (norm_sub_le _ _).trans (by linarith [hG _ hyh, hG _ hy])

/-- Under the Riemann hypothesis the first Riesz remainder is `O(√y)` on `y ≥ 1`. -/
theorem exists_abs_re_rieszRemainder_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ≥ (1 : ℝ),
      |((1 : PrimitiveDirichletCharacter).rieszRemainder y).re| ≤ C * Real.sqrt y := by
  obtain ⟨C, hC⟩ := PrimitiveDirichletCharacter.exists_norm_rieszRemainder_one_le_rpow
    (riemannHypothesis_iff_zeroFreeRightOf.mp hRH)
  have hC0 : 0 ≤ C := by
    have := hC 1 le_rfl
    rw [Real.one_rpow, mul_one] at this
    exact (norm_nonneg _).trans this
  refine ⟨C, hC0, fun y hy ↦ (Complex.abs_re_le_norm _).trans ?_⟩
  have := hC y hy
  rwa [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_eq_rpow] at this

end RHShortPrimes
