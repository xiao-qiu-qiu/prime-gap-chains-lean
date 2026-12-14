import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FunProp

open MeasureTheory Finset Real
open scoped FourierTransform SchwartzMap ContDiff
noncomputable section
namespace PrimeGapChains

variable {ι : Type*} [Fintype ι]

abbrev Frequency (ι : Type*) := EuclideanSpace ℝ ι

def freqWeight (u : Frequency ι) (i : ι) : ℂ :=
  1 - (2 * π * u i : ℝ) * Complex.I

def kernel (u x : Frequency ι) : ℂ :=
  Complex.exp (-(∑ i, freqWeight u i * (x i : ℂ)))

theorem kernel_phase (u x : Frequency ι) :
    kernel u x = Complex.exp (-(∑ i, (x i : ℂ))) *
      Complex.exp ((2 * π * inner ℝ u x : ℝ) * Complex.I) := by
  rw [kernel, ← Complex.exp_add, EuclideanSpace.inner_eq_star_dotProduct]
  congr 1
  simp only [dotProduct, Pi.star_apply, star_trivial, Complex.ofReal_mul,
    Complex.ofReal_sum, mul_sum, sum_mul, ← sum_neg_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [freqWeight, Complex.ofReal_mul]
  ring

theorem kernel_integral (g : SchwartzMap (Frequency ι) ℂ) (x : Frequency ι) :
    (∫ u, (𝓕 g) u * kernel u x) = Complex.exp (-(∑ i, (x i : ℂ))) * g x := by
  have hi := congrFun (g.continuous.fourierInv_fourier_eq g.integrable
    (𝓕 g : SchwartzMap (Frequency ι) ℂ).integrable) x
  change 𝓕⁻ (⇑(𝓕 g : SchwartzMap (Frequency ι) ℂ)) x = g x at hi
  rw [Real.fourierInv_eq'] at hi
  rw [← hi, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    rw [kernel_phase,smul_eq_mul]
    ring

theorem fourier_kernel_representation (F : Frequency ι → ℂ) (hF : HasCompactSupport F)
    (hd : ContDiff ℝ ∞ F) :
    ∃ Φ : SchwartzMap (Frequency ι) ℂ, ∀ x, F x = ∫ u, Φ u * kernel u x := by
  let g (x : Frequency ι) := Complex.exp (∑ i, (x i : ℂ)) * F x
  have hg : HasCompactSupport g := hF.mul_left
  have hdg : ContDiff ℝ ∞ g := by
    apply ContDiff.mul _ hd
    apply ContDiff.cexp
    apply ContDiff.sum
    intro i _
    exact Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  let G := hg.toSchwartzMap hdg
  refine ⟨𝓕 G,fun x => ?_⟩
  rw [kernel_integral]
  change F x = _ * (Complex.exp (∑ i, (x i : ℂ)) * F x)
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

end PrimeGapChains
