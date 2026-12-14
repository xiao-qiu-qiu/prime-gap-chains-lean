import FourierKernel

/-! Polynomially weighted Schwartz integrals and truncation at frequency `√L`. -/

open MeasureTheory Filter Real
noncomputable section

namespace PrimeGapChains

variable {ι : Type*} [Fintype ι]

theorem schwartz_moment (Φ : SchwartzMap (Frequency ι) ℂ) (D : ℕ) :
    Integrable (fun u => ‖Φ u‖ * (1 + ‖u‖) ^ D) := by
  have hg : Integrable (fun u => 2 ^ D * (‖Φ u‖ + ‖u‖ ^ D * ‖Φ u‖)) :=
    (Φ.integrable.norm.add (Φ.integrable_pow_mul volume D)).const_mul _
  refine hg.mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  rcases le_total ‖u‖ 1 with h | h
  · have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖u‖) (by linarith : 1 + ‖u‖ ≤ 2) D
    refine (mul_le_mul_of_nonneg_left he (norm_nonneg (Φ u))).trans ?_
    rw [mul_comm ‖Φ u‖]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖u‖) (by linarith : 1 + ‖u‖ ≤ 2 * ‖u‖) D
    refine (mul_le_mul_of_nonneg_left he (norm_nonneg (Φ u))).trans ?_
    rw [mul_pow, mul_comm ‖Φ u‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem measurableSet_frequencyBox (L : ℝ) :
    MeasurableSet {u : Frequency ι | ∀ i, |2 * π * u i| ≤ √L} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const

theorem measurableSet_frequencyTail (L : ℝ) :
    MeasurableSet {u : Frequency ι | ¬∀ i, |2 * π * u i| ≤ √L} :=
  (measurableSet_frequencyBox L).compl

theorem schwartz_mul_integrable (Φ : SchwartzMap (Frequency ι) ℂ) (D : ℕ) {B : ℝ}
    {f : Frequency ι → ℂ} (hm : Measurable f) (hf : ∀ u, ‖f u‖ ≤ B * (1 + ‖u‖) ^ D) :
    Integrable (fun u => Φ u * f u) := by
  refine ((schwartz_moment Φ D).const_mul B).mono'
    (Φ.continuous.measurable.mul hm).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [norm_mul, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (hf u) (norm_nonneg _)

private theorem tail_scale_le {u : Frequency ι} {L : ℝ} (hL : 0 < L)
    (hu : ¬∀ i, |2 * π * u i| ≤ √L) (k : ℕ) :
    L ^ k ≤ (2 * π) ^ (2 * k) * (1 + ‖u‖) ^ (2 * k) := by
  obtain ⟨i, hi⟩ := not_forall.mp hu
  have hcoord : |u i| ≤ ‖u‖ := by simpa using PiLp.norm_apply_le u i
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at hi
  have he : √L ≤ 2 * π * (1 + ‖u‖) := (lt_of_not_ge hi).le.trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h := pow_le_pow_left₀ (sqrt_nonneg _) he (2 * k)
  rwa [pow_mul, sq_sqrt hL.le, mul_pow] at h

private theorem tail_pointwise (Φ : SchwartzMap (Frequency ι) ℂ) {C L : ℝ}
    (hC : 0 < C) (hL : 0 < L) (D N A : ℕ) (f : Frequency ι → ℂ)
    (hf : ∀ u, ‖f u‖ ≤ C * L ^ N * (1 + ‖u‖) ^ D)
    (u : Frequency ι) (hu : ¬∀ i, |2 * π * u i| ≤ √L) :
    ‖Φ u * f u‖ ≤ C * (2 * π) ^ (2 * (N + (A + 1))) / L ^ (A + 1) *
      (‖Φ u‖ * (1 + ‖u‖) ^ (D + 2 * (N + (A + 1)))) := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (hf u) (norm_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), pow_add (1 + ‖u‖)]
  have h := mul_le_mul_of_nonneg_left (tail_scale_le hL hu (N + (A + 1)))
    (by positivity : 0 ≤ C * ‖Φ u‖ * (1 + ‖u‖) ^ D)
  rw [pow_add L] at h
  exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))

/-- The threshold in `L` is uniform over the entire class of polynomially bounded factors. -/
theorem eventually_schwartz_tail (Φ : SchwartzMap (Frequency ι) ℂ) {C : ℝ}
    (hC : 0 < C) (D N A : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ f : Frequency ι → ℂ,
      (∀ u, ‖f u‖ ≤ C * L ^ N * (1 + ‖u‖) ^ D) →
      ‖∫ u in {u : Frequency ι | ¬∀ i, |2 * π * u i| ≤ √L}, Φ u * f u‖ ≤ 1 / L ^ A := by
  let k := 2 * (N + (A + 1))
  let g := fun u : Frequency ι => ‖Φ u‖ * (1 + ‖u‖) ^ (D + k)
  let B := C * (2 * π) ^ k
  have hg : Integrable g := schwartz_moment Φ _
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (B * ∫ u, g u)] with L hL hB
  intro f hf
  have hi := hg.const_mul (B / L ^ (A + 1))
  refine (norm_integral_le_of_norm_le hi.integrableOn ?_).trans ?_
  · exact (ae_restrict_mem (measurableSet_frequencyTail L)).mono
      (fun u hu => tail_pointwise Φ hC hL D N A f hf u hu)
  · refine (setIntegral_le_integral hi (Eventually.of_forall fun u => ?_)).trans ?_
    · unfold B g
      positivity
    · rw [integral_const_mul, div_mul_eq_mul_div]
      refine (div_le_div_of_nonneg_right hB (by positivity : 0 ≤ L ^ (A + 1))).trans_eq ?_
      rw [pow_succ]
      field_simp

end PrimeGapChains
