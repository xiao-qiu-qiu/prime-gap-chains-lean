import MarkedSquare
import ChenSumsDefs

open Finset Function
open scoped Classical
noncomputable section
namespace PrimeGapChains

abbrev PairPoint := ℕ × (Bool → ℕ)

def pairSample (X : ℝ) (B : Finset ℕ) : Finset PairPoint :=
  Ioc ⌊X⌋₊ ⌊2 * X⌋₊ ×ˢ ((Fintype.piFinset fun _ : Bool => B).filter Injective)

def pairValue (x : PairPoint) : ℕ := x.1 + x.2 true

def preSieved (w : ℝ) (m : ℕ) : Prop := ∀ p ∈ m.primeFactors, w < (p : ℝ)

variable {J κ : Type*} [Fintype J] [DecidableEq J]

def pairWeight (color : J → κ) (B : κ → Finset ℕ) (G : J → ℝ → ℝ) (d : J → ℕ)
    (c : (J → ℕ) → ℝ) (w X : ℝ) (x : PairPoint) : ℝ :=
  if preSieved w (pairValue x) then
    (1 / X) * (primeMark (some (x.2 false)) x.1 *
      slotWeight color (fun k => B k \ univ.image x.2) G d c X x.1 ^ 2)
  else 0

theorem pairWeight_nonneg (color : J → κ) (B : κ → Finset ℕ) (G : J → ℝ → ℝ) (d : J → ℕ)
    (c : (J → ℕ) → ℝ) (w : ℝ) {X : ℝ} (hx : 0 < X) (x : PairPoint) :
    0 ≤ pairWeight color B G d c w X x := by
  unfold pairWeight primeMark
  split_ifs <;> positivity

def pairMass (color : J → κ) (B : κ → Finset ℕ) (G : J → ℝ → ℝ) (d : J → ℕ)
    (c : (J → ℕ) → ℝ) (k : κ) (w X : ℝ) : ℝ :=
  ∑ x ∈ pairSample X (B k), pairWeight color B G d c w X x

end PrimeGapChains
