import PairSample
import SharpPair

open Finset Filter Real
namespace PrimeGapChains

/-- Distribution and sifted mass bounds for the pre-sieved ordered-pair sample. -/
def ChenPairInput : Prop :=
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {ξ Λ : κ → ℝ} {ε : ℝ}
    {B : ℝ → κ → Finset ℕ}, Regions B ξ → ∀ t : Tuned ξ Λ ε,
    2 * (∑ i, (t.d i : ℝ) * t.b i) < 0.0000005 →
    ∀ k : κ, ∃ C : ℕ, 2 ≤ C ∧ ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop,
      let w := log X ^ C
      let c := (deleteCoeff (t.T k))^[2] (powerCoeff t.d t.a)
      let A := pairMass Prod.fst (B X) t.G t.d c k w X
      chenResidual w X (pairSample X (B X k)) pairValue
        (pairWeight Prod.fst (B X) t.G t.d c w X) A ≤ η ∧
      A * siftEuler w (X ^ (0.16129 : ℝ)) ≤
        exp (-eulerMascheroniConstant) / 0.16129 * (ξ k ^ 2 * coeffMass t.w t.d c) + η

end PrimeGapChains
