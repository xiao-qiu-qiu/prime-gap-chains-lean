import Mathlib.NumberTheory.Chebyshev

open Real Filter
namespace PrimeGapChains

theorem period_bound {L : ℝ} (hL : 1 ≤ L) :
    (primorial ⌊log L / 4⌋₊ : ℝ) ≤ √L := by
  have hl := log_nonneg hL
  have ht := Chebyshev.theta_le_log4_mul_x (show 0 ≤ log L / 4 by positivity)
  rw [Chebyshev.theta_eq_log_primorial] at ht
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp : 0 < (primorial ⌊log L / 4⌋₊ : ℝ) := by exact_mod_cast primorial_pos _
  rw [← log_le_log_iff hp (by positivity), log_sqrt (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h4 hl]

theorem period_ratio : Tendsto (fun L : ℝ => (primorial ⌊log L / 4⌋₊ : ℝ) / L) atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sqrt_atTop.inv_tendsto_atTop)
  · filter_upwards [eventually_gt_atTop 0] with L hL using by positivity
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hp : 0 < L := by linarith
  rw [div_le_iff₀ hp]
  refine (period_bound hL).trans_eq ?_
  change √L = (√L)⁻¹ * L
  rw [inv_mul_eq_div, eq_div_iff (by positivity), mul_self_sqrt hp.le]

end PrimeGapChains
