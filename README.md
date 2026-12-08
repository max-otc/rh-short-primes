# RHShortPrimes: primes in short intervals under the Riemann hypothesis

A Lean 4 library. Under Mathlib's `RiemannHypothesis` there is a constant `C > 0` such that for every large `x` the interval `(x, x + C √x (log x)²]` contains a prime.

**Hypothesis.** The Riemann hypothesis enters as an argument `hRH : RiemannHypothesis`, Mathlib's statement. L. Alpöge's Lean development [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) proves `riemannHypothesis : RiemannHypothesis` on the same Lean and Mathlib versions. This library does not import it.

**Theorems** (namespace `RHShortPrimes`):

| Theorem | Statement | File |
|---|---|---|
| `exists_prime_short_interval` | `RiemannHypothesis → ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∃ p, p.Prime ∧ x < p ∧ p ≤ x + C √x (log x)²` | `ShortIntervals.lean` |
| `exists_prime_short_interval_nat` | the same for natural `x`, with `x ≤ p` | `ShortIntervals.lean` |
| `exists_psi_add_sub_psi_ge` | `RiemannHypothesis → ∃ E ≥ 0`, for `x ≥ 900` and `2 √x ≤ H ≤ x`: `ψ(x + H) - ψ(x) ≥ H - 2 √x - E √x (log x)²` | `ShortIntervals.lean` |
| `exists_abs_re_rieszRemainder_sub_le` | `RiemannHypothesis →` `|R(y + h) - R(y)| ≤ K (h / √y) log(12 y / h + 2)² + K'` for `1 ≤ y`, `0 < h ≤ y` | `ZeroSums.lean` |
| `exists_sum_zetaZeroMult_min_le` | `RiemannHypothesis →` `Σ_{ρ ∈ S} m_ρ min(u / ‖ρ‖, v / ‖ρ‖²) ≤ K u log(4v/u + 2)²` for every finite set `S` of zeros | `ZeroSums.lean` |
| `psi_mul_sub_le_and` | `ψ(y)(y' - y) ≤ y S(y') - y' S(y) ≤ ψ(y')(y' - y)` for the first Riesz sum `S` | `PrimeSide.lean` |
| `sum_log_mul_min_le` | `Σ_{k<N} log(k+2) min(a/(k+1), b/(k+1)²) ≤ 14 a log(b/a + 2)²` for `0 < a ≤ b` | `RealSums.lean` |

Every theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

**Earlier work.** Lean proofs of the same consequence of RH were public before this library: google-deepmind/cryptids (RH ⇒ |ψ(x) − x| ≤ (7/8)√x (log x)², 9 Oct 2026) and ChironTheCentaur/rh-lab-littlewood-mod4 (`LeanClassics/Cramer.lean`, a prime in (x, x + C√x log x], 26 Nov 2026, a shorter interval than here). This library takes a different route, through Tau Ceti's first Riesz remainder, and also gives a lower bound for ψ(x + H) − ψ(x) for every H in [2√x, x].

**Method.** Let `R(y)` be the first Riesz remainder of ζ, that is `Σ_{n ≤ y} Λ(n)(y/n - 1) - y log y + (1 + γ) y`. Tau Ceti's explicit formula writes `R(y)` as `Σ_ρ m_ρ y^ρ / (ρ(1 - ρ))` plus a gamma term and `log 2π`. Under the Riemann hypothesis each zero term of `R(y + h) - R(y)` is at most `m_ρ min(h / (√y ‖ρ‖), 3 √y / ‖ρ‖²)`. The zero counts in unit height bands, `O(log T)` each, then give `|R(y + h) - R(y)| ≪ (h / √y) (log y)² + 1`. A comparison of `S` at the cutoffs `y` and `y + h`, with `h = √x`, gives `ψ(x + H) - ψ(x) ≥ H - O(√x (log x)²)`. With `ψ - θ = O(√x)`, the interval `(x, x + H]` contains a prime when `H = C √x (log x)²`. No contour integral is needed beyond Tau Ceti's formula.

**Credits.**
- L. Alpöge: the Lean proof of the Riemann hypothesis, and the normalisation of the first Riesz remainder (`Formalism.Gz`) that Tau Ceti follows.
- [Tau Ceti](https://github.com/TauCetiProject/TauCeti), commit `1fb0789b`, Apache-2.0: the first Riesz explicit formula for ζ (`PrimitiveDirichletCharacter.rieszRemainder_one_eq_riemannZetaRieszZeroSide`), its bound under a zero-free half-plane (`exists_norm_rieszRemainder_one_le_rpow`), zero multiplicities and band counts (`exists_sum_zetaZeroMult_le_of_abs_im_sub_le`, `sum_filter_floor_abs_im_eq_le_of_band_le`).
- [Mathlib](https://github.com/leanprover-community/mathlib4), commit `31ce06ea`: `RiemannHypothesis`, Chebyshev's `ψ` and `θ`, the bound `ψ - θ = O(√x)` (`Chebyshev.psi_sub_theta_le_mul_sqrt`), harmonic numbers, the mean value inequality, and the growth of `log`.
- The mathematics: H. von Koch (1901), `ψ(x) = x + O(√x (log x)²)` under the Riemann hypothesis; H. Cramér (1920), prime gaps `O(√p log p)` under the Riemann hypothesis; H. Davenport, *Multiplicative Number Theory*, Ch. 17–18.

**Build.** Lean v4.37.0-rc1.

    lake exe cache get
    LAKE_CONFIG=$PWD/lakefile.toml lake cache get --package TauCeti --service tauceti-public --repo TauCetiProject/TauCeti --mappings-only
    LAKE_CONFIG=$PWD/lakefile.toml lake build

The first line fetches Mathlib's build cache. The next two fetch the Tau Ceti modules that the library imports from Tau Ceti's public cache. Without them, `lake build` compiles those modules from source.

**License.** Apache-2.0 (`LICENSE`). Mathlib and Tau Ceti keep their own licenses (Apache-2.0).

Max Guillabert (CRX), 8 December 2026.
