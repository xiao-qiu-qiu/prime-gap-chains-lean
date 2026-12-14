import TunedMoments

open Finset Filter
namespace PrimeGapChains

/-- The one extra analytic estimate used for the strengthened window counts.
The auxiliary tolerance is chosen after the weight has been fixed. -/
def SharpPairBound : Prop :=
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {ξ Λ : κ → ℝ} {ε : ℝ}
    {B : ℝ → κ → Finset ℕ}, Regions B ξ → ∀ t : Tuned ξ Λ ε,
    2 * (∑ i, (t.d i : ℝ) * t.b i) < 0.0000005 →
    ∀ (k : κ) (η : ℝ), 0 < η → ∀ᶠ X : ℝ in atTop,
      dyadicMean X (fun n => t.weight B X n * regionCount (B X) k n *
        ((regionCount (B X) k n : ℝ) - 1)) ≤
        3.9989 * ξ k ^ 2 * coeffMass t.w t.d
          ((deleteCoeff (t.T k))^[2] (powerCoeff t.d t.a)) / t.Z + η

end PrimeGapChains
