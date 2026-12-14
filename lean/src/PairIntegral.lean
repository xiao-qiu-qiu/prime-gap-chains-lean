import PoleFibers
import KernelDerivative
import Mathlib.MeasureTheory.Integral.Pi

/-! Half-line parameters for the double fibers and the Fourier integral of the pole kernel. -/

open MeasureTheory Finset Filter
noncomputable section
namespace PrimeGapChains

variable {ι : Type*} [Fintype ι]

/-- Each double fiber receives its own parameter. Singleton coordinates are evaluated at zero. -/
def pairPoint (b : ι → ℕ) (s : ↥(pairs b) → ℝ) (i : ι) : ℝ :=
  if h : b i ∈ pairs b then s ⟨b i, h⟩ else 0

def pairDomain (b : ι → ℕ) : Set (↥(pairs b) → ℝ) :=
  Set.pi Set.univ fun _ => Set.Ioi 0

private def pairExp (b : ι → ℕ) (u : Frequency ι) (y : ↥(pairs b)) (t : ℝ) :=
  Complex.exp (-(∑ i with b i = y.val, freqWeight u i) * t)

theorem kernel_pairPoint (b : ι → ℕ) (u : Frequency ι) (s : ↥(pairs b) → ℝ) :
    kernel u (WithLp.toLp 2 (pairPoint b s)) = ∏ y : ↥(pairs b), pairExp b u y (s y) := by
  let t : ℕ → ℝ := fun y => if h : y ∈ pairs b then s ⟨y, h⟩ else 0
  have he : ∑ i, freqWeight u i * (t (b i) : ℂ) =
      ∑ y ∈ pairs b, (∑ i with b i = y, freqWeight u i) * (t y : ℂ) := by
    have hz : ∑ i, freqWeight u i * (t (b i) : ℂ) =
        ∑ i with b i ∈ pairs b, freqWeight u i * (t (b i) : ℂ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : b i ∈ pairs b <;> simp [t, hi]
    rw [hz, ← sum_fiberwise_eq_sum_filter]
    apply sum_congr rfl
    intro y _
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  change Complex.exp (-(∑ i, freqWeight u i * (t (b i) : ℂ))) = _
  rw [he, ← sum_attach, ← sum_neg_distrib, Complex.exp_sum]
  refine prod_congr rfl fun y _ => ?_
  simp [pairExp, t, y.property]

theorem integral_kernel_pairPoint (b : ι → ℕ) (u : Frequency ι) :
    (∫ s in pairDomain b, kernel u (WithLp.toLp 2 (pairPoint b s))) =
      ∏ y ∈ pairs b, (∑ i with b i = y, freqWeight u i)⁻¹ := by
  simp_rw [kernel_pairPoint]
  rw [pairDomain, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (E := fun _ : ↥(pairs b) => ℝ) (pairExp b u),
    ← prod_attach (pairs b)]
  refine prod_congr rfl ?_
  intro y _
  exact (pair_integral b u y.property).2

private theorem norm_pairExp (b : ι → ℕ) (u : Frequency ι) (y : ↥(pairs b)) (t : ℝ) :
    ‖pairExp b u y t‖ = Real.exp (-2 * t) := by
  rw [pairExp, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.re_sum]
  simp [freqWeight, (mem_filter.mp y.property).2]

private theorem pair_decay_integrable (b : ι → ℕ) :
    IntegrableOn (fun s => ∏ y : ↥(pairs b), Real.exp (-2 * s y)) (pairDomain b) := by
  rw [IntegrableOn, pairDomain, volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (f := fun _ t => Real.exp (-2 * t))
    (fun _ => integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0)

theorem pair_joint_integrable (b : ι → ℕ) (Φ : SchwartzMap (Frequency ι) ℂ) :
    Integrable (fun p : Frequency ι × (↥(pairs b) → ℝ) =>
      Φ p.1 * (∏ i, freqWeight p.1 i) * kernel p.1 (WithLp.toLp 2 (pairPoint b p.2)))
      (volume.prod (volume.restrict (pairDomain b))) := by
  have hΦ : Integrable (fun u => Φ u * ∏ i, freqWeight u i) := by
    simpa [listWeight] using listWeight_integrable Φ (univ : Finset ι).toList
  have hmeas : Continuous (fun p : Frequency ι × (↥(pairs b) → ℝ) =>
      Φ p.1 * (∏ i, freqWeight p.1 i) * kernel p.1 (WithLp.toLp 2 (pairPoint b p.2))) := by
    simp_rw [kernel_pairPoint]
    unfold pairExp freqWeight
    fun_prop
  refine (hΦ.norm.mul_prod (pair_decay_integrable b)).mono' hmeas.aestronglyMeasurable ?_
  refine Eventually.of_forall fun p => ?_
  rw [norm_mul, kernel_pairPoint, norm_prod]
  simp only [norm_pairExp, le_refl]

theorem pair_outer_integrable (b : ι → ℕ) (Φ : SchwartzMap (Frequency ι) ℂ) :
    IntegrableOn (fun s => ∫ u, Φ u * (∏ i, freqWeight u i) *
      kernel u (WithLp.toLp 2 (pairPoint b s))) (pairDomain b) :=
  (pair_joint_integrable b Φ).integral_prod_right

variable [DecidableEq ι]

theorem integral_poleKernel_pairs (b : ι → ℕ) (Φ : SchwartzMap (Frequency ι) ℂ)
    (h : ∀ y ∈ univ.image b, #{i | b i = y} ≤ 2) :
    (∫ u, Φ u * poleKernel b u) =
      ∫ s in pairDomain b, ∫ u, Φ u * (∏ i, freqWeight u i) *
        kernel u (WithLp.toLp 2 (pairPoint b s)) := by
  rw [← integral_integral_swap (f := fun u s => Φ u * (∏ i, freqWeight u i) *
    kernel u (WithLp.toLp 2 (pairPoint b s))) (pair_joint_integrable b Φ)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [integral_const_mul, integral_kernel_pairPoint, poleKernel_pairs b u h, mul_assoc]

/-- The coordinates in `l` run over all variables once, in any order. -/
theorem integral_poleKernel_iterNeg (b : ι → ℕ) {Φ : SchwartzMap (Frequency ι) ℂ}
    {F : (ι → ℝ) → ℂ} (hF : ∀ x, F x = ∫ u, Φ u * kernel u (WithLp.toLp 2 x))
    (h : ∀ y ∈ univ.image b, #{i | b i = y} ≤ 2)
    {l : List ι} (hl : l.Nodup) (hall : l.toFinset = univ) :
    IntegrableOn (fun s => iterNeg l F (pairPoint b s)) (pairDomain b) ∧
      (∫ u, Φ u * poleKernel b u) = ∫ s in pairDomain b, iterNeg l F (pairPoint b s) := by
  simp_rw [iterNeg_integral_nodup hF hl, hall]
  exact ⟨pair_outer_integrable b Φ, integral_poleKernel_pairs b Φ h⟩

end PrimeGapChains
end
