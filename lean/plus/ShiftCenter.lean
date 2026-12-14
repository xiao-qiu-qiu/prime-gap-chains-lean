import PreSieveCount
import CollisionSieveSum

open Finset Real
open scoped Classical
noncomputable section
namespace PrimeGapChains.ShiftModel

theorem center_bound {D : Finset ℕ} {X w B : ℝ} {a b : ℕ} {F : ℕ → ℝ}
    (hx : 2 ≤ X) (hone : 1 ∈ D)
    (hD : ∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ X) :
    (∑ d ∈ D, (4 : ℝ) ^ d.primeFactors.card * |siftDefect X w a b F d|) ≤
      (1 + (1 + log X) ^ 8) *
        (∑ d ∈ D, (4 : ℝ) ^ d.primeFactors.card *
          |shiftMeasure X w a b F d - B / d.totient|) := by
  let E (d : ℕ) := |shiftMeasure X w a b F d - B / d.totient|
  let A := ∑ d ∈ D, (4 : ℝ) ^ d.primeFactors.card * E d
  have he : |B - shiftMeasure X w a b F 1| ≤ A := by
    have h := single_le_sum (f := fun d : ℕ => (4 : ℝ) ^ d.primeFactors.card * E d)
      (fun _ _ => mul_nonneg (by positivity) (abs_nonneg _)) hone
    rw [abs_sub_comm]
    simpa only [E,Nat.primeFactors_one,card_empty,pow_zero,one_mul,
      Nat.totient_one,Nat.cast_one,div_one] using h
  have hA := (abs_nonneg _).trans he
  calc
    _ ≤ ∑ d ∈ D, ((4 : ℝ) ^ d.primeFactors.card * E d +
        ((4 : ℝ) ^ d.primeFactors.card / d.totient) * A) := by
      refine sum_le_sum fun d _ => ?_
      rw [siftDefect_eq,div_mul_eq_mul_div, mul_div_assoc, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (abs_sub_le _ (B / d.totient) _).trans (add_le_add le_rfl ?_)
      rw [← sub_div,abs_div,abs_of_nonneg (show 0 ≤ (d.totient : ℝ) from Nat.cast_nonneg _)]
      exact div_le_div_of_nonneg_right he (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul, add_mul,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sift_reciprocal_bound hx hD) hA)

theorem center_absorb {X M : ℝ} (A : ℕ) (hl : 1 ≤ log X) (hm : 0 < M)
    (hM : 257 * M ≤ log X) :
    (1 + (1 + log X)^8) * (M * (1 / log X ^ (A + 9))) ≤ 1 / log X ^ A := by
  have h := zero_lt_one.trans_le hl
  have he : 1 + (1 + log X)^8 ≤ 257 * log X ^ 8 := by
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + log X)
      (by linarith : 1 + log X ≤ 2 * log X) 8
    rw [mul_pow] at ht
    linarith [one_le_pow₀ hl (n := 8)]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ M * (1 / log X ^ (A + 9)))).trans ?_
  rw [pow_add]
  field_simp
  linarith

end PrimeGapChains.ShiftModel
