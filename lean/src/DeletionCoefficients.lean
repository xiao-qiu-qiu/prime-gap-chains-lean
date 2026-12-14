import PoissonBox

/-! Coefficients of a finite product weight before and after deletion. -/

open Finset
noncomputable section

namespace PrimeGapChains

variable {J : Type*} [Fintype J] [DecidableEq J]

def deleteCoeff (T : Finset J) (c : (J → ℕ) → ℝ) (n : J → ℕ) : ℝ :=
  c n + ∑ i ∈ T, c (n + Pi.single i 1)

def powerCoeff (d : J → ℕ) (a : J → ℝ) (n : J → ℕ) : ℝ :=
  if n ∈ degreeBox d then ∏ i, a i ^ n i else 0

def coeffMass (w : J → ℝ) (d : J → ℕ) (c : (J → ℕ) → ℝ) : ℝ :=
  ∑ n ∈ degreeBox d, (c n) ^ 2 * boxMass w n

end PrimeGapChains
