import AnalyticNumberTheory.SieveMethods.LinearSieveFunctions
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Real AnalyticNumberTheory.SieveMethods
namespace PrimeGapChains

private theorem tenth_mono {f f' : ℝ → ℝ}
    (hd : ∀ u ∈ Icc (0 : ℝ) 0.1, HasDerivAt f (f' u) u)
    (hpos : ∀ u ∈ Icc (0 : ℝ) 0.1, 0 ≤ f' u) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 0.1) :
    f 0 ≤ f u :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 0.1)
    (fun _ h => (hd _ h).continuousAt.continuousWithinAt)
    (fun _ h => (hd _ (interior_subset h)).hasDerivWithinAt)
    (fun _ h => hpos _ (interior_subset h)) ⟨le_rfl, by norm_num⟩ hu hu.1

private theorem chen_log_bounds {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 0.1) :
    u - u ^ 2 / 2 ≤ log (1 + u) ∧ log (1 + u) ≤ u - 0.45 * u ^ 2 := by
  have hlog (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 0.1) :
      HasDerivAt (fun x => log (1 + x)) (1 / (1 + t)) t :=
    ((hasDerivAt_id' t).const_add 1).log (by linarith [ht.1])
  constructor
  · have h := tenth_mono (f := fun t => log (1+t) - (t - t^2 / 2))
        (f' := fun t => 1 / (1+t) - (1-t)) (by
          intro t ht
          have hd := hasDerivAt_id' t
          convert (hlog t ht).sub (hd.sub ((hd.pow 2).div_const 2)) using 1
          ring) (by
          intro t ht
          rw [sub_nonneg, le_div_iff₀ (by linarith [ht.1] : 0 < 1 + t)]
          nlinarith [sq_nonneg t]) hu
    norm_num at h
    linarith
  · have h := tenth_mono (f := fun t => (t - 0.45 * t^2) - log (1+t))
        (f' := fun t => (1 - 0.9*t) - 1 / (1+t)) (by
          intro t ht
          have hd := hasDerivAt_id' t
          convert (hd.sub ((hd.pow 2).const_mul 0.45)).sub (hlog t ht) using 1
          ring) (by
          intro t ht
          rw [sub_nonneg, div_le_iff₀ (by linarith [ht.1] : 0 < 1 + t)]
          nlinarith [ht.1, ht.2]) hu
    norm_num at h
    linarith

theorem chen_lower_point {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 0.1) :
    exp eulerMascheroniConstant * 0.9 * (1.1 - u) * u ≤ linearSieveLower (2 + u) := by
  rw [linearSieveLower_eq_of_le_four ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    show (2 : ℝ) + u - 1 = 1 + u by ring,
    le_div_iff₀ (by linarith [hu.1] : 0 < 2 + u)]
  have h : 0.9 * (1.1 - u) * u * (2 + u) ≤ 2 * log (1 + u) := by
    have h1 : 0.9 * (1.1 - u) ≤ 1 - u := by linarith [hu.2]
    have h2 := mul_le_mul_of_nonneg_right h1 hu.1
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 + u by linarith [hu.1])
    linarith only [h3, (chen_log_bounds hu).1, pow_nonneg hu.1 3]
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos eulerMascheroniConstant).le]

private theorem chen_upper_deriv {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 0.1) :
    linearSieveLower (2 + u) ≤ exp eulerMascheroniConstant * (u - 0.9 * u ^ 2) := by
  rw [linearSieveLower_eq_of_le_four ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    show (2 : ℝ) + u - 1 = 1 + u by ring,
    div_le_iff₀ (by linarith [hu.1] : 0 < 2 + u)]
  have h : 2 * log (1 + u) ≤ (u - 0.9 * u ^ 2) * (2 + u) := by
    linarith only [(chen_log_bounds hu).2, mul_le_mul_of_nonneg_right hu.2 (sq_nonneg u),
      sq_nonneg u]
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos eulerMascheroniConstant).le]

theorem chen_profile_upper :
    linearSieveUpper 3.1 ≤ (2 * exp eulerMascheroniConstant / 3.1) *
      (1 + 0.1^2 / 4 - 3 * 0.1^3 / 20) := by
  let E := exp eulerMascheroniConstant
  let f := fun u : ℝ => E * (2 + u^2 / 2 - 0.3 * u^3) - (3+u) * linearSieveUpper (3+u)
  have hd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 0.1) :
      HasDerivAt f (E * (u - 0.9 * u^2) - linearSieveLower (2+u)) u := by
    have h := hasDerivAt_id' u
    have hp := (((((h.pow 2).div_const 2).const_add 2).sub
      ((h.pow 3).const_mul 0.3))).const_mul E
    have ht := (hasDerivAt_mul_linearSieveFunction true
      (show (2 : ℝ) < 3 + u by linarith [hu.1])).comp u (h.const_add 3)
    rw [show (3 : ℝ) + u - 1 = 2 + u by ring, Bool.not_true] at ht
    convert hp.sub ht using 1
    · rfl
    unfold linearSieveLower
    ring
  have h := tenth_mono hd (fun _ hu => sub_nonneg.mpr (chen_upper_deriv hu))
    (show (0.1 : ℝ) ∈ Icc (0 : ℝ) 0.1 from ⟨by norm_num,le_rfl⟩)
  unfold f E at h
  rw [add_zero (3 : ℝ), linearSieveUpper_eq_of_le_three ⟨by norm_num,le_rfl⟩,
    show (3 : ℝ) + 0.1 = 3.1 by norm_num] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 3.1)]
  linarith only [h]

end PrimeGapChains
