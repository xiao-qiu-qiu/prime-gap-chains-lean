import FourierEuler
import EulerMajorant
import HFactor
import ZetaProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Finset MeasureTheory Real
open scoped Topology
noncomputable section
namespace PrimeGapChains
open EulerExpansion LocalFactors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def primeFactor (b : ι → ℕ) (m : Option ℕ) (z : ι → ℂ) (p : Nat.Primes) : ℂ :=
  P p.val univ (fun i => b i % p.val) (excluded m p.val) (weight p.val z)

def eulerValue (b : ι → ℕ) (m : Option ℕ) (z : ι → ℂ) : ℂ :=
  ∏' p, primeFactor b m z p

omit [DecidableEq ι] [Fintype ι] in
theorem spectral_re (X : ℝ) (u : Frequency ι) (i : ι) :
    (spectral X u i).re = 1 / log X := by
  simp [spectral, freqWeight, Complex.div_ofReal_re]

theorem hasProd_primeFactor (b : ι → ℕ) (m : Option ℕ) {z : ι → ℂ}
    (hz : ∀ i, 0 ≤ (z i).re)
    (hh : HasProd (fun p : Nat.Primes => Hfactor b m z p.val) (Hproduct b m z))
    {v : ℂ} (hv : HasProd (fun p : Nat.Primes => B p.val univ b (weight p.val z)) v) :
    HasProd (primeFactor b m z) (Hproduct b m z * v) := by
  have he : primeFactor b m z = fun p : Nat.Primes =>
      Hfactor b m z p.val * B p.val univ b (weight p.val z) := by
    funext p
    rw [Hfactor, div_mul_cancel₀ _ (B_ne_zero p.property.two_le
      (fun S _ => weight_norm_le p.property.two_le (fun i _ => hz i) (subset_univ S)))]
    rfl
  rw [he]
  exact hh.mul hv

private def values (S : Finset Nat.Primes) : Finset ℕ := S.image (fun p => p.val)

private theorem values_prime (S : Finset Nat.Primes) (p : ℕ) (hp : p ∈ values S) : p.Prime := by
  obtain ⟨q,_,rfl⟩ := mem_image.mp hp
  exact q.property

private theorem finite_values (S : Finset Nat.Primes) (b : ι → ℕ) (m : Option ℕ) (z : ι → ℂ) :
    finiteProduct (values S) b m z = ∏ p ∈ S, primeFactor b m z p := by
  let g (p : ℕ) := P p univ (fun i => b i % p) (excluded m p) (weight p z)
  change (∏ p ∈ (values S).attach, g p.val) = _
  rw [prod_attach (values S) g, values, prod_image]
  · rfl
  · intro p _ q _ he
    exact Subtype.ext he

private theorem eventually_values (X s : ℝ) :
    ∀ᶠ S : Finset Nat.Primes in atTop, ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X ^ s → p ∈ values S := by
  have h : ∀ᶠ S : Finset Nat.Primes in atTop, ∀ p ∈ Nat.primesLE ⌊X ^ s⌋₊, p ∈ values S := by
    apply (eventually_all_finset _).mpr
    intro p hp
    let q : Nat.Primes := ⟨p,Nat.prime_of_mem_primesLE hp⟩
    filter_upwards [eventually_ge_atTop ({q} : Finset Nat.Primes)] with S hS
    exact mem_image.mpr ⟨q,hS (mem_singleton_self _),rfl⟩
  filter_upwards [h] with S hS p hp hle
  exact hS p (Nat.mem_primesLE.mpr ⟨Nat.le_floor hle,hp⟩)

theorem continuous_primeFactor (X : ℝ) (b : ι → ℕ) (m : Option ℕ) (p : Nat.Primes) :
    Continuous (fun u : Frequency ι => primeFactor b m (spectral X u) p) := by
  have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  simp only [primeFactor, P, weight, Complex.cpow_def_of_ne_zero hp, spectral, freqWeight]
  fun_prop

theorem eventually_euler_integral (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∀ᶠ X : ℝ in atTop, ∀ (b : ι → ℕ) (m : Option ℕ),
    (∀ u : Frequency ι, Multipliable (primeFactor b m (spectral X u))) →
    let f := fun u : Frequency ι => eulerValue b m (spectral X u)
    Measurable f ∧ (∀ u, ‖f u‖ ≤ 2 ^ exponent ι * log X ^ exponent ι) ∧
    ∀ (s : ℝ) (F : (ι → ℝ) → ℝ) (Φ : SchwartzMap (Frequency ι) ℂ), simplexSupport s F →
      (∀ x, (F x : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x)) →
      (arithmeticDensity X s F b m : ℂ) = ∫ u, Φ u * f u := by
  filter_upwards [eventually_gt_atTop 1, tendsto_log_atTop.eventually
    (eventually_euler_majorant ι)] with X hx hmaj
  intro b m hprod f
  let g (S : Finset Nat.Primes) (u : Frequency ι) := ∏ p ∈ S, primeFactor b m (spectral X u) p
  have hg (S : Finset Nat.Primes) : Continuous (g S) :=
    continuous_finsetProd _ fun p _ => continuous_primeFactor X b m p
  have ht (u : Frequency ι) : Tendsto (fun S => g S u) atTop (𝓝 (f u)) :=
    (hprod u).hasProd
  let C : ℝ := 2 ^ exponent ι * log X ^ exponent ι
  have hb (S : Finset Nat.Primes) (u : Frequency ι) : ‖g S u‖ ≤ C := by
    unfold g
    rw [← finite_values]
    exact hmaj _ (values_prime S) b m _ (spectral_re X u)
  refine ⟨measurable_of_tendsto_metrizable' atTop (fun S => (hg S).measurable)
    (tendsto_pi_nhds.mpr ht),
    fun u => le_of_tendsto (ht u).norm (Eventually.of_forall fun S => hb S u), ?_⟩
  intro s F Φ hs hf
  have hi : Tendsto (fun S => ∫ u, Φ u * g S u) atTop (𝓝 (∫ u, Φ u * f u)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖Φ u‖ * C)
    · exact Eventually.of_forall fun S => (Φ.continuous.mul (hg S)).aestronglyMeasurable
    · exact Eventually.of_forall fun S => Eventually.of_forall fun u => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb S u) (norm_nonneg _)
    · exact Φ.integrable.norm.mul_const C
    · exact Eventually.of_forall fun u => (ht u).const_mul _
  apply tendsto_nhds_unique _ hi
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_values X s] with S hS
  simp only [g, ← finite_values]
  exact arithmetic_transform (values_prime S) hx hS b m hs Φ hf

end PrimeGapChains
