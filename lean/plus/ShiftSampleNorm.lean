import SiftDefect

open Finset Filter Real Function
open scoped Classical Topology
noncomputable section
namespace PrimeGapChains

theorem siftDefectNorm_nonneg (X w : ℝ) (a b : ℕ) (F : ℕ → ℝ) :
    0 ≤ siftDefectNorm X w a b F :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (abs_nonneg _)

theorem siftDefectNorm_sum {I : Type*} (X w : ℝ) (a b : ℕ) (s : Finset I) (F : I → ℕ → ℝ) :
    siftDefectNorm X w a b (fun z => ∑ i ∈ s, F i z) ≤
      ∑ i ∈ s, siftDefectNorm X w a b (F i) := by
  have he (d : ℕ) : siftDefect X w a b (fun z => ∑ i ∈ s, F i z) d =
      ∑ i ∈ s, siftDefect X w a b (F i) d := by
    unfold siftDefect
    rw [← mul_sum, sum_comm (s := s)]
    apply congrArg (fun y : ℝ => 1 / X * y)
    refine sum_congr rfl fun z _ => ?_
    by_cases h : preSieved w (z+b)
    · simp only [h,↓reduceIte,mul_sum,sum_mul]
    · simp [h]
  unfold siftDefectNorm
  rw [sum_comm (s := s)]
  refine sum_le_sum fun d _ => ?_
  rw [he,← mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

theorem siftDefectNorm_mul (X w : ℝ) (a b : ℕ) (t : ℝ) (F : ℕ → ℝ) :
    siftDefectNorm X w a b (fun z => t * F z) = |t| * siftDefectNorm X w a b F := by
  have he (d : ℕ) : siftDefect X w a b (fun z => t * F z) d = t * siftDefect X w a b F d := by
    unfold siftDefect
    conv_rhs =>
      rw [mul_left_comm t]
      arg 2
      rw [mul_sum]
    apply congrArg (fun y : ℝ => 1 / X * y)
    refine sum_congr rfl fun z _ => ?_
    split <;> ring
  unfold siftDefectNorm
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [he, abs_mul, mul_left_comm]

namespace ShiftSample

variable {κ J : Type*} [Fintype J] [DecidableEq J]

def pairs (U : Finset ℕ) :=
  (Fintype.piFinset fun _ : Bool => U).filter Injective

def erasePair (B : κ → Finset ℕ) (p : Bool → ℕ) (k : κ) := B k \ univ.image p

def pairSlot (color : J → κ) (B : κ → Finset ℕ) (G : J → ℝ → ℝ) (d : J → ℕ)
    (c : (J → ℕ) → ℝ) (X : ℝ) (p : Bool → ℕ) (z : ℕ) :=
  slotWeight color (erasePair B p) G d c X z ^ 2

theorem residual_le (color : J → κ) (B : κ → Finset ℕ) (G : J → ℝ → ℝ) (d : J → ℕ)
    (c : (J → ℕ) → ℝ) (k : κ) (w X : ℝ) :
    chenResidual w X (pairSample X (B k)) pairValue
      (pairWeight color B G d c w X) (pairMass color B G d c k w X) ≤
    ∑ p ∈ pairs (B k), siftDefectNorm X w (p false) (p true) (pairSlot color B G d c X p) := by
  let W := pairWeight color B G d c w X
  let F := pairSlot color B G d c X
  have he (q : ℕ) : (∑ x ∈ pairSample X (B k) with q ∣ pairValue x, W x) -
      pairMass color B G d c k w X / q.totient =
      ∑ p ∈ pairs (B k), siftDefect X w (p false) (p true) (F p) q := by
    change _ - (∑ x ∈ pairSample X (B k), W x) / q.totient = _
    rw [sum_filter,sum_div,← sum_sub_distrib,pairSample,sum_product,sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [siftDefect, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold W F pairSlot erasePair pairWeight pairValue
    by_cases hs : preSieved w (z + p true) <;> by_cases ht : q ∣ z + p true <;>
      simp only [hs,ht,↓reduceIte] <;> ring
  unfold chenResidual siftDefectNorm
  rw [sum_comm (s := pairs (B k))]
  refine sum_le_sum fun q _ => ?_
  rw [he,← mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

end ShiftSample
end PrimeGapChains
