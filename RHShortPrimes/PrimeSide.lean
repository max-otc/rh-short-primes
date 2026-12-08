/-
Copyright (c) 2026 CRX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Chebyshev's function between two cutoffs of the first Riesz sum

For `0 < y ≤ y'`, the combination `y S(y') - y' S(y)` of the first Riesz sums
`S(y) = ∑_{n ≤ y} Λ(n) (y / n - 1)` lies between `ψ(y) (y' - y)` and `ψ(y') (y' - y)`.
-/

@[expose] public section

open Real Finset ArithmeticFunction

namespace RHShortPrimes

/-- The first Riesz sum `∑_{n ≤ y} Λ(n) (y / n - 1)`. -/
noncomputable def rieszSumReal (y : ℝ) : ℝ := ∑ n ∈ Ioc 0 ⌊y⌋₊, Λ n * (y / n - 1)

/-- For `0 < y ≤ y'`: `ψ(y) (y' - y) ≤ y S(y') - y' S(y) ≤ ψ(y') (y' - y)`. -/
theorem psi_mul_sub_le_and {y y' : ℝ} (hy : 0 < y) (hyy' : y ≤ y') :
    Chebyshev.psi y * (y' - y) ≤ y * rieszSumReal y' - y' * rieszSumReal y ∧
      y * rieszSumReal y' - y' * rieszSumReal y ≤ Chebyshev.psi y' * (y' - y) := by
  have hfl : ⌊y⌋₊ ≤ ⌊y'⌋₊ := Nat.floor_le_floor hyy'
  have hsplit : ∀ f : ℕ → ℝ, ∑ n ∈ Ioc 0 ⌊y'⌋₊, f n =
      ∑ n ∈ Ioc 0 ⌊y⌋₊, f n + ∑ n ∈ Ioc ⌊y⌋₊ ⌊y'⌋₊, f n :=
    fun f ↦ (sum_Ioc_consecutive f (Nat.zero_le _) hfl).symm
  have hmid : y * rieszSumReal y' - y' * rieszSumReal y =
      (y' - y) * Chebyshev.psi y + ∑ n ∈ Ioc ⌊y⌋₊ ⌊y'⌋₊, Λ n * (y * (y' / n - 1)) := by
    unfold rieszSumReal Chebyshev.psi
    rw [hsplit (fun n ↦ Λ n * (y' / n - 1))]
    simp only [mul_add, mul_sum]
    rw [add_sub_right_comm, ← sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun n _ ↦ by ring
    · exact sum_congr rfl fun n _ ↦ by ring
  have hpsi : Chebyshev.psi y' = Chebyshev.psi y + ∑ n ∈ Ioc ⌊y⌋₊ ⌊y'⌋₊, Λ n := by
    unfold Chebyshev.psi
    exact hsplit _
  have hnew : ∀ n ∈ Ioc ⌊y⌋₊ ⌊y'⌋₊,
      0 ≤ Λ n * (y * (y' / n - 1)) ∧ Λ n * (y * (y' / n - 1)) ≤ Λ n * (y' - y) := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ioc.1 hn
    have hyn : y < n := (Nat.floor_lt hy.le).1 h1
    have hny' : (n : ℝ) ≤ y' := (Nat.le_floor_iff (by linarith)).1 h2
    have hn0 : (0 : ℝ) < n := hy.trans hyn
    have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
    have hy'n : 1 ≤ y' / n := (one_le_div hn0).2 hny'
    refine ⟨mul_nonneg hΛ (mul_nonneg hy.le (by linarith)), mul_le_mul_of_nonneg_left ?_ hΛ⟩
    have : y * (y' / n) ≤ y' := by
      rw [mul_div_assoc', div_le_iff₀ hn0]
      nlinarith
    rw [mul_sub, mul_one]
    linarith
  rw [hmid, hpsi]
  constructor
  · have := sum_nonneg fun n hn ↦ (hnew n hn).1
    linarith
  · have := sum_le_sum fun n hn ↦ (hnew n hn).2
    rw [← sum_mul] at this
    linarith

end RHShortPrimes
