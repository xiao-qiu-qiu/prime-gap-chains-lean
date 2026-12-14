import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Compactly supported smooth cutoffs with near-optimal energy on the positive half-line. -/

open MeasureTheory Set Filter
open scoped ContDiff

namespace PrimeGapChains

private theorem density_energy {c : ℝ} (f : ContDiffBump c) :
    0 < (∫ t, (f.normed volume t) ^ 2) ∧
      (∫ t, (f.normed volume t) ^ 2) ≤ 1 / (2 * f.rIn) := by
  have hg : Integrable (fun t => (f.normed volume t) ^ 2) := by
    apply (f.continuous_normed.pow 2).integrable_of_hasCompactSupport
    simp only [sq]
    exact f.hasCompactSupport_normed.mul_right
  constructor
  · apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hg).mpr
    have he : Function.support (fun t => f.normed volume t ^ 2) =
        Function.support (f.normed volume) := by ext; simp [Function.mem_support]
    rw [he]
    exact (integral_pos_iff_support_of_nonneg f.nonneg_normed f.integrable_normed).mp
      (by rw [f.integral_normed]; exact zero_lt_one)
  · have hb (x : ℝ) : f.normed volume x ^ 2 ≤ (1 / (2 * f.rIn)) * f.normed volume x := by
      rw [sq]
      apply mul_le_mul_of_nonneg_right _ (f.nonneg_normed _)
      simpa only [Real.volume_real_closedBall f.rIn_pos.le] using
        f.normed_le_div_measure_closedBall_rIn (μ := volume) x
    refine (integral_mono hg (f.integrable_normed.const_mul _) hb).trans_eq ?_
    rw [integral_const_mul, f.integral_normed, mul_one]

/-- Multiply a reverse primitive by its reflection. On the positive half-line the
reflected factor is identically one, and it cuts off the negative half-line smoothly. -/
private theorem channel_of_density {a b : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : Function.support g ⊆ Ioo a b) (hm : (∫ t, g t) = 1) :
    ∃ F : ℝ → ℝ, HasCompactSupport F ∧ ContDiff ℝ ∞ F ∧ F 0 = 1 ∧
      (∀ t, b ≤ t → F t = 0) ∧ ∀ t, 0 ≤ t → deriv F t = -g t := by
  let G (x : ℝ) := ∫ t in x..b, g t
  have hd (x : ℝ) : HasDerivAt G (-g x) x :=
    intervalIntegral.integral_hasDerivAt_left (hg.continuous.intervalIntegrable x b)
      hg.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have hG : ContDiff ℝ ∞ G := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun x => (hd x).differentiableAt, ?_⟩
    rw [show deriv G = fun x => -g x from funext (fun x => (hd x).deriv)]
    exact hg.neg
  have hlo (x : ℝ) (hx : x ≤ 0) : G x = 1 := by
    refine (intervalIntegral.integral_eq_integral_of_support_subset ?_).trans hm
    exact fun t ht => ⟨(hx.trans ha).trans_lt (hs ht).1, (hs ht).2.le⟩
  have hhi (x : ℝ) (hx : b ≤ x) : G x = 0 := by
    unfold G
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]
    have he : ∀ t ∈ Ioc b x, g t = 0 := by
      intro t ht
      exact not_ne_iff.mp (fun h => (hs (show t ∈ Function.support g from h)).2.not_ge ht.1.le)
    rw [setIntegral_congr_fun measurableSet_Ioc he]
    simp
  refine ⟨fun t => G t * G (-t), ?_, hG.mul (hG.comp contDiff_neg), by simp [hlo],
    fun t ht => by simp [hhi t ht], ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -b) (b := b))
    intro t ht
    change G t * G (-t) ≠ 0 at ht
    exact ⟨le_of_not_gt fun h => ht (by rw [hhi (-t) (by linarith), mul_zero]),
      le_of_not_gt fun h => ht (by rw [hhi t h.le, zero_mul])⟩
  · intro t ht
    have hn : g (-t) = 0 := by
      by_contra h
      exact (hs (show -t ∈ Function.support g from h)).1.not_ge (by linarith)
    have hm' := (hd t).mul ((hd (-t)).comp t (hasDerivAt_id' t).neg)
    change deriv (G * fun x => G (-x)) t = _
    simpa [Function.comp_def, hn, hlo (-t) (by linarith)] using hm'.deriv

theorem exists_smooth_channel {a b η : ℝ} (ha : 0 ≤ a) (hab : a < b) (hη : 0 < η) :
    ∃ F : ℝ → ℝ, HasCompactSupport F ∧ ContDiff ℝ ∞ F ∧ F 0 = 1 ∧
      (∀ t, b ≤ t → F t = 0) ∧
      (∀ t, 0 ≤ t → t ≤ a ∨ b ≤ t → deriv F t = 0) ∧
      0 < (∫ t in Ioi (0 : ℝ), (deriv F t) ^ 2) ∧
      (∫ t in Ioi (0 : ℝ), (deriv F t) ^ 2) < 1 / (b - a) + η := by
  have hd := sub_pos.mpr hab
  let M := 1 / (b - a) + η
  have hM : 0 < M := by unfold M; positivity
  have hlt : 1 / M < b - a := by
    rw [div_lt_iff₀ hM]
    unfold M
    rw [mul_add, mul_one_div_cancel hd.ne']
    exact lt_add_of_pos_right _ (mul_pos hd hη)
  obtain ⟨d, hdm, hdb⟩ := exists_between hlt
  have hd0 := (one_div_pos.mpr hM).trans hdm
  let f : ContDiffBump ((a + b) / 2) := ⟨d / 2, (b - a) / 2, by linarith, by linarith⟩
  let g := f.normed volume
  have hs : Function.support g ⊆ Ioo a b := by
    rw [show Function.support g = _ from f.support_normed_eq]
    intro t ht
    change dist t ((a + b) / 2) < (b - a) / 2 at ht
    rw [Real.dist_eq, abs_lt] at ht
    constructor <;> linarith
  have hout (t : ℝ) (ht : t ≤ a ∨ b ≤ t) : g t = 0 := by
    by_contra hn
    have hi := hs (show t ∈ Function.support g from hn)
    exact ht.elim hi.1.not_ge hi.2.not_ge
  obtain ⟨F, hc, hF, hzero, htop, hderiv⟩ :=
    channel_of_density (g := g) ha f.contDiff_normed hs f.integral_normed
  refine ⟨F, hc, hF, hzero, htop, fun t ht h => by rw [hderiv t ht, hout t h, neg_zero], ?_⟩
  have he : (∫ t in Ioi (0 : ℝ), (deriv F t) ^ 2) = ∫ t, g t ^ 2 := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), g t ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [hderiv t (mem_Ioi.mp ht).le, neg_sq]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
        rw [hout t (.inl ((not_lt.mp (mt mem_Ioi.mpr ht)).trans ha)), zero_pow (by decide)]
  rw [he]
  refine ⟨(density_energy f).1, (density_energy f).2.trans_lt ?_⟩
  change 1 / (2 * (d / 2)) < M
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), div_lt_iff₀ hd0, mul_comm]
  exact (div_lt_iff₀ hM).mp hdm

end PrimeGapChains
