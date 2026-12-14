import SlotWeight
import RegionCount

open Finset Function
open scoped Classical
noncomputable section
namespace PrimeGapChains

variable {J κ A P : Type*} [Fintype J] [DecidableEq J] [Fintype A] [Fintype P]

/-- Auxiliary shifts are distinct, and are removed from the remaining slot sums.
The mark selects one genuine prime. The other shifts get a squared majorant. -/
def markedSquare (color : J → κ) (B : κ → Finset ℕ) (G : J → ℝ → ℝ)
    (d : J → ℕ) (c : (J → ℕ) → ℝ) (aux : A → κ) (e : P → A) (m : Option A)
    (F : ℝ → ℝ) (X : ℝ) (z : ℕ) : ℝ :=
  ∑ w ∈ Fintype.piFinset (B ∘ aux) with Injective w,
    primeMark (m.map w) z * (∏ i : P, channelSum X F z (w (e i))) ^ 2 *
      slotWeight color (fun k => B k \ univ.image w) G d c X z ^ 2

end PrimeGapChains
