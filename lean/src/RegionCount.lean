import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
namespace PrimeGapChains

def regionCount {κ : Type*} (B : κ → Finset ℕ) (k : κ) (n : ℕ) : ℕ :=
  #{a ∈ B k | Nat.Prime (n + a)}

noncomputable def dyadicMean (X : ℝ) (f : ℕ → ℝ) : ℝ :=
  1 / X * ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f n

end PrimeGapChains
