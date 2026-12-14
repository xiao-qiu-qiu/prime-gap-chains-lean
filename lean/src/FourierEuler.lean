import ArithmeticReduction
import EulerExpansion
import FourierKernel

open MeasureTheory Finset Real
open scoped Classical ContDiff
noncomputable section
namespace PrimeGapChains
open EulerExpansion

variable {ι : Type*} [Fintype ι]

theorem real_kernel_representation (F : (ι → ℝ) → ℝ)
    (hF : HasCompactSupport F) (hd : ContDiff ℝ ∞ F) :
    ∃ Φ : SchwartzMap (Frequency ι) ℂ, ∀ x, (F x : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  have hc : HasCompactSupport (fun x : Frequency ι => (F (e x) : ℂ)) := by
    exact (hF.comp_homeomorph e.toHomeomorph).comp_left Complex.ofReal_zero
  obtain ⟨Φ,hΦ⟩ := fourier_kernel_representation _ hc
    (Complex.ofRealCLM.contDiff.comp (hd.comp e.contDiff))
  exact ⟨Φ,fun x => hΦ (WithLp.toLp 2 x)⟩

def spectral (X : ℝ) (u : Frequency ι) (i : ι) : ℂ := freqWeight u i / log X

theorem kernel_log (X : ℝ) (u : Frequency ι) {d : ι → ℕ} (hd : ∀ i, d i ≠ 0) :
    kernel u (WithLp.toLp 2 (logCoords X d)) = ∏ i, (d i : ℂ) ^ (-spectral X u i) := by
  rw [kernel, ← sum_neg_distrib, Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hd i)]
  congr 1
  change -(freqWeight u i * ((log (d i) / log X : ℝ) : ℂ)) = _
  rw [Complex.ofReal_div,Complex.natCast_log,spectral]
  ring

theorem kernel_integrable (Φ : SchwartzMap (Frequency ι) ℂ) (x : Frequency ι) :
    Integrable (fun u => Φ u * kernel u x) := by
  have hc : Continuous (fun u => Φ u * kernel u x) := by
    simp_rw [kernel_phase]
    fun_prop
  apply Integrable.mono' (Φ.integrable.norm.mul_const ‖Complex.exp (-(∑ i, (x i : ℂ)))‖)
    hc.aestronglyMeasurable
  filter_upwards with u
  simp [kernel_phase, Complex.norm_exp]

variable [DecidableEq ι]

def finiteProduct (P : Finset ℕ) (b : ι → ℕ) (m : Option ℕ) (z : ι → ℂ) : ℂ :=
  ∏ p : P, LocalFactors.P p.val univ (fun i => b i % p.val) (excluded m p)
    (LocalFactors.weight p.val z)

theorem finite_transform {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (X : ℝ)
    (b : ι → ℕ) (m : Option ℕ) (F : (ι → ℝ) → ℝ) (Φ : SchwartzMap (Frequency ι) ℂ)
    (hf : ∀ x, (F x : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x)) :
    (∑ d ∈ tuples P ι, density d b m * (divisorCoeff X F d : ℂ)) =
      ∫ u, Φ u * finiteProduct P b m (spectral X u) := by
  have hi (d : ι → ℕ) (hd : d ∈ tuples P ι) (u : Frequency ι) :
      Φ u * term d b m (spectral X u) =
        (density d b m * ∏ i, (ArithmeticFunction.moebius (d i) : ℂ)) *
        (Φ u * kernel u (WithLp.toLp 2 (logCoords X d))) := by
    rw [term, kernel_log X u (fun i => ((mem_tuples hp).mp hd i).1.ne_zero)]
    ring
  simp_rw [finiteProduct, ← finite_euler hp, mul_sum]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun d hd => ?_
    simp_rw [hi d hd, integral_const_mul, ← hf]
    simp [divisorCoeff, Complex.ofReal_prod, mul_assoc]
  · intro d hd
    simp_rw [hi d hd]
    exact (kernel_integrable Φ _).const_mul _

theorem supported_transform {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) {X s : ℝ}
    (hx : 1 < X) (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X ^ s → p ∈ P)
    (b : ι → ℕ) (m : Option ℕ) {F : (ι → ℝ) → ℝ} (hs : simplexSupport s F)
    (Φ : SchwartzMap (Frequency ι) ℂ)
    (hf : ∀ x, (F x : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x)) :
    (∑ d ∈ divisorBox ι X s, density d b m * (divisorCoeff X F d : ℂ)) =
      ∫ u, Φ u * finiteProduct P b m (spectral X u) := by
  rw [← finite_transform hp X b m F Φ hf]
  apply sum_subset
  · intro d hd
    apply (mem_tuples hp).mpr
    intro i
    refine ⟨(mem_divisorBox.mp hd).1 i,?_⟩
    intro p hpd
    have hprod : 0 < ∏ j, d j := prod_pos fun j _ =>
      Nat.pos_of_ne_zero ((mem_divisorBox.mp hd).1 j).ne_zero
    have hle := Nat.le_of_dvd hprod (dvd_prod_of_mem d (mem_univ i))
    have hd₀ := Nat.pos_of_ne_zero ((mem_divisorBox.mp hd).1 i).ne_zero
    have hpi := Nat.le_of_dvd hd₀ (Nat.dvd_of_mem_primeFactors hpd)
    exact hP _ (Nat.prime_of_mem_primeFactors hpd)
      ((Nat.cast_le.mpr (hpi.trans hle)).trans (mem_divisorBox.mp hd).2)
  · intro d _ hnot
    rw [not_ne_iff.mp (mt (coeff_supported hx hs) hnot),Complex.ofReal_zero,mul_zero]

def arithmeticDensity (X s : ℝ) (F : (ι → ℝ) → ℝ) (b : ι → ℕ) (m : Option ℕ) : ℝ :=
  match m with
  | none => densitySum X s F b
  | some a => markedDensitySum X s F b a

theorem arithmetic_transform {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) {X s : ℝ}
    (hx : 1 < X) (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X ^ s → p ∈ P)
    (b : ι → ℕ) (m : Option ℕ) {F : (ι → ℝ) → ℝ} (hs : simplexSupport s F)
    (Φ : SchwartzMap (Frequency ι) ℂ)
    (hf : ∀ x, (F x : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x)) :
    (arithmeticDensity X s F b m : ℂ) = ∫ u, Φ u * finiteProduct P b m (spectral X u) := by
  rw [← supported_transform hp hx hP b m hs Φ hf]
  cases m <;>
    simp [arithmeticDensity, densitySum, markedDensitySum, density, denominator,
      compatible_none, compatible_some, Complex.ofReal_sum, apply_ite Complex.ofReal,
      one_div, mul_comm]

end PrimeGapChains
