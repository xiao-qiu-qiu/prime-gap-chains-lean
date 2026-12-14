import ShiftSampleNorm

open Finset Function Filter Real
open scoped Classical
noncomputable section
namespace PrimeGapChains.ShiftSample

variable {J κ : Type} [Fintype J] [DecidableEq J]

def paths (color : J → κ) (B : κ → Finset ℕ) (p : Bool → ℕ) (r : J → ℕ) :=
  (Fintype.piFinset (fun i : Slot r => erasePair B p (color i.1))).filter Injective

def normalized (c : (J → ℕ) → ℝ) (r : J → ℕ) : ℝ :=
  c r / ∏ j, ((r j).factorial : ℝ)

def blocks {D : Type*} (r s : J → ℕ) (G : J → D) : Slot r ⊕ Slot s → D :=
  Sum.elim (fun i => G i.1) (fun i => G i.1)

def crossNorm (X w : ℝ) (color : J → κ) (B : κ → Finset ℕ) (G : J → ℝ → ℝ)
    (p : Bool → ℕ) (r s : J → ℕ) :=
  ∑ l ∈ paths color B p r, ∑ v ∈ paths color B p s,
    siftDefectNorm X w (p false) (p true)
      (divisorSum X (tensorWeight (blocks r s G)) (Sum.elim l v))

private theorem pairSlot_expand (color : J → κ) (B : κ → Finset ℕ) (G : J → ℝ → ℝ)
    (d : J → ℕ) (c : (J → ℕ) → ℝ) (X : ℝ) (p : Bool → ℕ) (z : ℕ) :
    pairSlot color B G d c X p z =
    ∑ r ∈ degreeBox d, ∑ s ∈ degreeBox d, normalized c r * normalized c s *
      ∑ l ∈ paths color B p r, ∑ v ∈ paths color B p s,
        divisorSum X (tensorWeight (blocks r s G)) (Sum.elim l v) z := by
  let V (r : J → ℕ) (l : Slot r → ℕ) := ∏ i, channelSum X (G i.1) z (l i)
  have he (r s : J → ℕ) (l : Slot r → ℕ) (v : Slot s → ℕ) :
      divisorSum X (tensorWeight (blocks r s G)) (Sum.elim l v) z = V r l * V s v := by
    rw [divisorSum_tensor, Fintype.prod_sum_type]
    rfl
  unfold pairSlot slotWeight
  rw [sq, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp_rw [he,← mul_sum]
  rw [← sum_mul]
  unfold normalized slotSum paths V
  ring

theorem pairSlot_bound (color : J → κ) (B : κ → Finset ℕ) (G : J → ℝ → ℝ)
    (d : J → ℕ) (c : (J → ℕ) → ℝ) (w X : ℝ) (p : Bool → ℕ) :
    siftDefectNorm X w (p false) (p true) (pairSlot color B G d c X p) ≤
    ∑ r ∈ degreeBox d, ∑ s ∈ degreeBox d,
      |normalized c r * normalized c s| * crossNorm X w color B G p r s := by
  rw [show pairSlot color B G d c X p = _ from
    funext (pairSlot_expand color B G d c X p)]
  apply (siftDefectNorm_sum X w _ _ (degreeBox d) _).trans
  refine sum_le_sum fun r _ => ?_
  apply (siftDefectNorm_sum X w _ _ (degreeBox d) _).trans
  refine sum_le_sum fun s _ => ?_
  rw [siftDefectNorm_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (siftDefectNorm_sum X w _ _ (paths color B p r) _).trans
  refine sum_le_sum fun l _ => ?_
  exact siftDefectNorm_sum X w _ _ _ (fun v =>
    divisorSum X (tensorWeight (blocks r s G)) (Sum.elim l v))

theorem residual_degrees (color : J → κ) (B : κ → Finset ℕ) (G : J → ℝ → ℝ)
    (d : J → ℕ) (c : (J → ℕ) → ℝ) (k : κ) (w X : ℝ) :
    chenResidual w X (pairSample X (B k)) pairValue
      (pairWeight color B G d c w X) (pairMass color B G d c k w X) ≤
    ∑ r ∈ degreeBox d, ∑ s ∈ degreeBox d,
      |normalized c r * normalized c s| * ∑ p ∈ pairs (B k), crossNorm X w color B G p r s := by
  apply (residual_le color B G d c k w X).trans
  apply (sum_le_sum (fun p _ => pairSlot_bound color B G d c w X p)).trans_eq
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun s _ => (mul_sum _ _ _).symm

end PrimeGapChains.ShiftSample
