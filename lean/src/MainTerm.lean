import AnalyticNumberTheory.PrimeDistribution.ArithmeticProgressions

open Filter Real MeasureTheory AnalyticNumberTheory.PrimeDistribution
namespace PrimeGapChains

noncomputable def mainTerm (x : ℝ) := log x / x * (logIntegral (2*x) - logIntegral x)

theorem mainTerm_bounds {x : ℝ} (hx : 2 ≤ x) :
    log x / log (2*x) ≤ mainTerm x ∧ mainTerm x ≤ 1 := by
  have hx₀ : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have hx' : x ≤ 2*x := by linarith
  have hi (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun t => (log t)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    have hc : ContinuousOn log (Set.Icc a b) := continuousOn_log.mono fun t ht =>
      (show 0 < t by linarith [ht.1]).ne'
    exact hc.inv₀ fun t ht =>
      (log_pos (by linarith [ht.1] : 1 < t)).ne'
  have he : logIntegral (2*x) - logIntegral x = ∫ t in x..2*x, (log t)⁻¹ := by
    unfold logIntegral
    exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (hi 2 x le_rfl hx) (hi x (2*x) hx hx')).symm
  have lo := intervalIntegral.integral_mono_on hx'
    (intervalIntegrable_const (c := (log (2*x))⁻¹)) (hi x (2*x) hx hx')
    (fun t ht => inv_anti₀ (hl.trans_le (log_le_log hx₀ ht.1)) (log_le_log (hx₀.trans_le ht.1) ht.2))
  have up := intervalIntegral.integral_mono_on hx' (hi x (2*x) hx hx')
    (intervalIntegrable_const (c := (log x)⁻¹)) (fun t ht => inv_anti₀ hl (log_le_log hx₀ ht.1))
  rw [intervalIntegral.integral_const, smul_eq_mul] at lo up
  unfold mainTerm
  rw [he]
  constructor
  · exact le_trans (by field_simp; norm_num) (mul_le_mul_of_nonneg_left lo (div_nonneg hl.le hx₀.le))
  · exact le_trans (mul_le_mul_of_nonneg_left up (div_nonneg hl.le hx₀.le)) (by field_simp; linarith)

theorem mainTerm_limit : Tendsto mainTerm atTop (nhds 1) := by
  have h : Tendsto (fun x : ℝ => 1 - log 2 / log (2*x)) atTop (nhds 1) := by
    have ht : Tendsto (fun x : ℝ => 2*x) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_nhds (x := log 2) |>.div_atTop (tendsto_log_atTop.comp ht))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hl := log_pos (by linarith : 1 < 2*x)
    refine le_trans ?_ (mainTerm_bounds hx).1
    field_simp
    linarith [log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith : x ≠ 0)]
  filter_upwards [eventually_ge_atTop 2] with x hx using (mainTerm_bounds hx).2

end PrimeGapChains
