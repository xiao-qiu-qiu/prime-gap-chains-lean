import SiftRange
import ChenProfileBand

open Finset
noncomputable section
namespace PrimeGapChains

def chenResidual {Ω : Type*} (w X : ℝ) (S : Finset Ω) (f : Ω → ℕ) (W : Ω → ℝ)
    (A : ℝ) : ℝ :=
  ∑ d ∈ (siftModulus w (X ^ (0.177419 : ℝ))).divisors.filter
      (fun d : ℕ => (d : ℝ) ≤ X ^ (0.499999 : ℝ)),
    (4 : ℝ) ^ d.primeFactors.card * |(∑ i ∈ S with d ∣ f i, W i) - A / d.totient|

def chenScore (w X : ℝ) (n : ℕ) : ℝ :=
  if n.Coprime (siftModulus w (X ^ (0.16129 : ℝ))) then
    1 - ((chenBand X).filter (· ∣ n)).card / (2 : ℝ)
  else 0

end PrimeGapChains
