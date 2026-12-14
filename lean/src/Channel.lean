import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory
open scoped ContDiff
namespace PrimeGapChains

noncomputable def energy (F : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (deriv F t) ^ 2

/-- Smooth channels whose derivatives have disjoint supports on the positive half-line. -/
structure ChannelBudget {N : ℕ} (ξ a τ : ℝ) (M : ℕ)
    (G : Fin N → ℝ → ℝ) (b : Fin N → ℝ) (d : Fin N → ℕ) : Prop where
  compact : ∀ i, HasCompactSupport (G i)
  smooth : ∀ i, ContDiff ℝ ∞ (G i)
  at_zero : ∀ i, G i 0 = 1
  b_pos : ∀ i, 0 < b i
  vanish : ∀ i t, b i ≤ t → G i t = 0
  deriv_zero : ∀ i, deriv (G i) 0 = 0
  disjoint : ∀ i j, i ≠ j → ∀ t, 0 < t → deriv (G i) t * deriv (G j) t = 0
  energy_pos : ∀ i, 0 < energy (G i)
  degree : ∀ i, 2 * (ξ * (a / N) ^ 2 * energy (G i)) + M + 2 ≤ (d i : ℝ)
  budget : ∑ i, (d i : ℝ) * b i < τ

end PrimeGapChains
