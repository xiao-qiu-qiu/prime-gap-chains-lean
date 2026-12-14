import PairSample

open Finset Filter Real
open scoped Classical
noncomputable section
namespace PrimeGapChains

def siftDefect (X w : ℝ) (a b : ℕ) (F : ℕ → ℝ) (d : ℕ) : ℝ :=
  (1 / X) * ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
    (if preSieved w (n+b) then primeMark (some a) n * F n else 0) *
      ((if d ∣ n+b then (1 : ℝ) else 0) - 1 / (d.totient : ℝ))

def siftDefectNorm (X w : ℝ) (a b : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (siftModulus w (X ^ (0.177419 : ℝ))).divisors.filter
      (fun d : ℕ => (d : ℝ) ≤ X ^ (0.499999 : ℝ)),
    (4 : ℝ) ^ d.primeFactors.card * |siftDefect X w a b F d|

def SiftShiftEstimate : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : ℕ) (H M : ℝ), 0 ≤ H → 0 < M →
    ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ᶠ X : ℝ in atTop,
      ∀ (a b : ℕ) (u : ι → ℕ) (G : (ι → ℝ) → ℝ),
        (a : ℝ) ≤ H * log X → (b : ℝ) ≤ H * log X → a ≠ b →
        (∀ i, (u i : ℝ) ≤ H * log X) → (∀ i, u i ≠ b) →
        simplexSupport 0.0000005 G → (∀ t, |G t| ≤ M) →
        siftDefectNorm X (log X ^ C) a b (divisorSum X G u) ≤ 1 / log X ^ A

end PrimeGapChains
