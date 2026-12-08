/-
Copyright (c) 2026 CRX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# A logarithmic sum with a two-regime weight

For `0 < a ≤ b`, `∑_{k < N} log (k + 2) · min (a / (k + 1), b / (k + 1)²) ≤ 14 a log (b / a + 2)²`.
The head `k + 1 ≤ ⌈b / a⌉` uses the harmonic bound; the tail telescopes against
`g n = (log n + 2) / n`.
-/

@[expose] public section

open Real Finset

namespace RHShortPrimes

/-- One telescoping step: `log (n + 1) / n² ≤ 2 (g n - g (n + 1))` with `g n = (log n + 2) / n`. -/
theorem log_succ_div_sq_le {n : ℝ} (hn : 1 ≤ n) :
    Real.log (n + 1) / n ^ 2 ≤
      2 * ((Real.log n + 2) / n - (Real.log (n + 1) + 2) / (n + 1)) := by
  have hn0 : 0 < n := by linarith
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn
  have hδ : Real.log (n + 1) - Real.log n ≤ 1 / n := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (n + 1) / n by positivity)
    rw [Real.log_div (by positivity) hn0.ne'] at h
    have : (n + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith
  have hδ0 : 0 ≤ Real.log (n + 1) - Real.log n := by
    have := Real.log_le_log hn0 (by linarith : n ≤ n + 1)
    linarith
  have hnδ : n * (Real.log (n + 1) - Real.log n) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hδ hn0.le
    rwa [mul_one_div_cancel hn0.ne'] at this
  have hδ1 : Real.log (n + 1) - Real.log n ≤ 1 := hδ.trans (by
    rw [div_le_one hn0]; exact hn)
  have key : 2 * ((Real.log n + 2) / n - (Real.log (n + 1) + 2) / (n + 1)) =
      2 * n * (n * (Real.log n - Real.log (n + 1)) + Real.log n + 2) / (n ^ 2 * (n + 1)) := by
    field_simp
    ring
  rw [key, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hn0.le (sub_nonneg.2 hnδ),
    mul_nonneg (sub_nonneg.2 hδ1) (by linarith : (0 : ℝ) ≤ n + 1),
    mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log n + 1) (by linarith : (0 : ℝ) ≤ n - 1),
    sq_nonneg n]

/-- The tail of the logarithmic sum: `∑_{M ≤ k < N} log (k + 2) / (k + 1)² ≤ 2 (log (M + 1) + 2) / (M + 1)`. -/
theorem sum_tail_le (M N : ℕ) :
    ∑ k ∈ range N, (if M ≤ k then Real.log ((k : ℝ) + 2) / ((k : ℝ) + 1) ^ 2 else 0) ≤
      2 * ((Real.log ((M : ℝ) + 1) + 2) / ((M : ℝ) + 1)) := by
  have hg : ∀ n : ℝ, 1 ≤ n → 0 ≤ (Real.log n + 2) / n := fun n hn ↦ by
    have := Real.log_nonneg hn
    have : 0 < n := by linarith
    positivity
  suffices h : ∀ N : ℕ,
      ∑ k ∈ range N, (if M ≤ k then Real.log ((k : ℝ) + 2) / ((k : ℝ) + 1) ^ 2 else 0) +
        2 * ((Real.log (((max N M : ℕ) : ℝ) + 1) + 2) / (((max N M : ℕ) : ℝ) + 1)) ≤
      2 * ((Real.log ((M : ℝ) + 1) + 2) / ((M : ℝ) + 1)) by
    have h1 := h N
    have h0 := hg (((max N M : ℕ) : ℝ) + 1) (by
      have := Nat.cast_nonneg (α := ℝ) (max N M); linarith)
    linarith
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    by_cases hMN : M ≤ N
    · rw [ite_eq_left hMN]
      have e1 : max (N + 1) M = N + 1 := max_eq_left (by omega)
      have e2 : max N M = N := max_eq_left hMN
      rw [e2] at ih
      rw [e1]
      have hstep := log_succ_div_sq_le (n := (N : ℝ) + 1)
        (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
      have e3 : ((N : ℝ) + 2) = (N : ℝ) + 1 + 1 := by ring
      push_cast
      rw [e3]
      linarith
    · rw [ite_eq_right hMN]
      have e1 : max (N + 1) M = M := max_eq_right (by omega)
      have e2 : max N M = M := max_eq_right (by omega)
      rw [e2] at ih
      rw [e1]
      linarith

/-- **The two-regime logarithmic sum.** For `0 < a ≤ b` and every `N`,
`∑_{k < N} log (k + 2) · min (a / (k + 1), b / (k + 1)²) ≤ 14 a log (b / a + 2)²`. -/
theorem sum_log_mul_min_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (N : ℕ) :
    ∑ k ∈ range N, Real.log ((k : ℝ) + 2) * min (a / ((k : ℝ) + 1)) (b / ((k : ℝ) + 1) ^ 2) ≤
      14 * a * Real.log (b / a + 2) ^ 2 := by
  set M : ℕ := ⌈b / a⌉₊ with hMdef
  have hba : 1 ≤ b / a := (one_le_div ha).2 hab
  have hM : b / a ≤ M := Nat.le_ceil _
  have hM' : (M : ℝ) < b / a + 1 := Nat.ceil_lt_add_one (by positivity)
  set L := Real.log (b / a + 2) with hLdef
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hLpos : (0.69 : ℝ) < L := by have := Real.log_two_gt_d9; linarith
  have hM1 : Real.log ((M : ℝ) + 1) ≤ L := Real.log_le_log (by positivity) (by linarith)
  have hM1' : 0 ≤ Real.log ((M : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) M; linarith)
  have hM0 : Real.log (M : ℝ) ≤ L := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
    · exact (Real.log_le_log (by exact_mod_cast hpos) (by linarith)).trans hM1
  have hterm : ∀ k ∈ range N,
      Real.log ((k : ℝ) + 2) * min (a / ((k : ℝ) + 1)) (b / ((k : ℝ) + 1) ^ 2) ≤
        (if k < M then Real.log ((M : ℝ) + 1) * a * ((k : ℝ) + 1)⁻¹ else 0) +
          b * (if M ≤ k then Real.log ((k : ℝ) + 2) / ((k : ℝ) + 1) ^ 2 else 0) := by
    intro k _
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hlog : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
    by_cases hk : k < M
    · rw [ite_eq_left hk, ite_eq_right (by omega), mul_zero, add_zero]
      calc Real.log ((k : ℝ) + 2) * min (a / ((k : ℝ) + 1)) (b / ((k : ℝ) + 1) ^ 2)
          ≤ Real.log ((k : ℝ) + 2) * (a / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hlog
        _ ≤ Real.log ((M : ℝ) + 1) * (a / ((k : ℝ) + 1)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply Real.log_le_log (by positivity)
            have : (k : ℝ) + 1 ≤ M := by exact_mod_cast hk
            linarith
        _ = _ := by ring
    · rw [ite_eq_right hk, ite_eq_left (by omega), zero_add]
      calc Real.log ((k : ℝ) + 2) * min (a / ((k : ℝ) + 1)) (b / ((k : ℝ) + 1) ^ 2)
          ≤ Real.log ((k : ℝ) + 2) * (b / ((k : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hlog
        _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have h1 : ∑ k ∈ range N, (if k < M then Real.log ((M : ℝ) + 1) * a * ((k : ℝ) + 1)⁻¹ else 0) ≤
      Real.log ((M : ℝ) + 1) * a * (1 + Real.log M) := by
    rw [← sum_filter]
    calc ∑ k ∈ (range N).filter (· < M), Real.log ((M : ℝ) + 1) * a * ((k : ℝ) + 1)⁻¹
        ≤ ∑ k ∈ range M, Real.log ((M : ℝ) + 1) * a * ((k : ℝ) + 1)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro k hk
            simp only [mem_filter, mem_range] at hk ⊢
            exact hk.2
          · intro k _ _
            positivity
      _ = Real.log ((M : ℝ) + 1) * a * (harmonic M : ℝ) := by
          rw [← mul_sum]
          congr 1
          simp [harmonic]
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M) (by positivity)
  have h2 := sum_tail_le M N
  have hbM : b / ((M : ℝ) + 1) ≤ a := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ ha).1 hM
    nlinarith
  have h2' : b * ∑ k ∈ range N, (if M ≤ k then Real.log ((k : ℝ) + 2) / ((k : ℝ) + 1) ^ 2 else 0)
      ≤ 2 * a * (Real.log ((M : ℝ) + 1) + 2) := by
    have hb : 0 ≤ b := by linarith
    calc b * ∑ k ∈ range N, (if M ≤ k then Real.log ((k : ℝ) + 2) / ((k : ℝ) + 1) ^ 2 else 0)
        ≤ b * (2 * ((Real.log ((M : ℝ) + 1) + 2) / ((M : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h2 hb
      _ = 2 * (Real.log ((M : ℝ) + 1) + 2) * (b / ((M : ℝ) + 1)) := by ring
      _ ≤ 2 * (Real.log ((M : ℝ) + 1) + 2) * a :=
          mul_le_mul_of_nonneg_left hbM (by positivity)
      _ = _ := by ring
  have h3 : Real.log ((M : ℝ) + 1) * a * (1 + Real.log M) ≤ L * a * (1 + L) := by
    have hlM : 0 ≤ 1 + Real.log (M : ℝ) := by
      rcases Nat.eq_zero_or_pos M with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero]; norm_num
      · have := Real.log_nonneg (show (1 : ℝ) ≤ M by exact_mod_cast hpos); linarith
    calc Real.log ((M : ℝ) + 1) * a * (1 + Real.log M) ≤ L * a * (1 + Real.log M) := by
          gcongr
      _ ≤ L * a * (1 + L) := by gcongr
  nlinarith [mul_pos ha (by linarith : (0 : ℝ) < L), sq_nonneg L, ha]

end RHShortPrimes
