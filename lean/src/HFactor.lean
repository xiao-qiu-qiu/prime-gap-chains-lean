import EulerExpansion

noncomputable section
namespace PrimeGapChains.LocalFactors

open Finset EulerExpansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Hfactor (b : ι → ℕ) (m : Option ℕ) (z : ι → ℂ) (p : ℕ) : ℂ :=
  P p univ (fun i => b i % p) (excluded m p) (weight p z) / B p univ b (weight p z)

def Hproduct (b : ι → ℕ) (m : Option ℕ) (z : ι → ℂ) : ℂ :=
  ∏' p : Nat.Primes, Hfactor b m z p.val

end PrimeGapChains.LocalFactors
