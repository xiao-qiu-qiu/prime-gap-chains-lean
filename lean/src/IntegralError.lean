import SchwartzTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace PrimeGapChains

theorem log_power_over_sqrt (D : ℕ) :
    Tendsto (fun L : ℝ => (1 + log L) ^ D / √L) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (D : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  simp only [Real.rpow_natCast, ← Real.sqrt_eq_rpow] at h
  have ht := h.const_mul (2 ^ D : ℝ)
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have := log_nonneg hx
    positivity
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hx
  rw [← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by linarith) (by linarith) _) (sqrt_nonneg _)

variable {ι : Type*} [Fintype ι]

/-- A common bound on the retained frequencies and polynomial growth on the tail
give a cutoff independent of the family of integrands. -/
theorem eventually_integral_error (Φ : SchwartzMap (Frequency ι) ℂ)
    {C K : ℝ} (hC : 0 < C) (hK : 0 ≤ K) (D N J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ f : Frequency ι → ℂ, Measurable f →
      (∀ u, ‖f u‖ ≤ C * L ^ N * (1 + ‖u‖) ^ D) →
      (∀ u, (∀ i, |2 * π * u i| ≤ √L) →
        ‖f u‖ ≤ K * ((1 + log L) ^ J / √L) * (1 + ‖u‖) ^ D) →
      ‖∫ u, Φ u * f u‖ < ε := by
  let g := fun u : Frequency ι => ‖Φ u‖ * (1 + ‖u‖) ^ D
  have hg : Integrable g := schwartz_moment Φ D
  have ht : Tendsto (fun L : ℝ => K * ((1 + log L) ^ J / √L) * (∫ u, g u) + 1 / L ^ 1)
      atTop (𝓝 0) := by
    simpa using (((log_power_over_sqrt J).const_mul K).mul_const (∫ u, g u)).add
      (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop
        (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
  filter_upwards [eventually_ge_atTop 1, eventually_schwartz_tail Φ hC D N 1,
    ht.eventually (gt_mem_nhds hε)] with L hL htail hsmall
  intro f hm hf hb
  let A := K * ((1 + log L) ^ J / √L)
  have hA : 0 ≤ A := by
    have := log_nonneg hL
    unfold A
    positivity
  have hi := schwartz_mul_integrable Φ D hm hf
  have hfront : ‖∫ u in {u : Frequency ι | ∀ i, |2 * π * u i| ≤ √L}, Φ u * f u‖ ≤
      A * ∫ u, g u := by
    have hAg := hg.const_mul A
    refine (norm_integral_le_of_norm_le hAg.integrableOn ?_).trans ?_
    · filter_upwards [ae_restrict_mem (measurableSet_frequencyBox L)] with u hu
      rw [norm_mul]
      unfold g
      rw [mul_left_comm A]
      exact mul_le_mul_of_nonneg_left (hb u hu) (norm_nonneg _)
    · rw [← integral_const_mul]
      exact setIntegral_le_integral hAg (Eventually.of_forall fun u => by unfold g; positivity)
  rw [← integral_add_compl (measurableSet_frequencyBox L) hi]
  exact ((norm_add_le _ _).trans (add_le_add hfront (htail f hf))).trans_lt hsmall

end PrimeGapChains
