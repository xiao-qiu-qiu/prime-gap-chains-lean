import PatternMoment
import TensorPole
import Channel

open Filter Finset MeasureTheory Real
open scoped Classical ContDiff Topology
noncomputable section
namespace PrimeGapChains
open PatternSplit

def channelSum (X : ℝ) (G : ℝ → ℝ) (n a : ℕ) : ℝ :=
  ∑ d ∈ (n+a).divisors, (ArithmeticFunction.moebius d : ℝ) * G (log d / log X)

theorem channelSum_prime {X ρ : ℝ} {G : ℝ → ℝ} {n a : ℕ}
    (hx : 1 < X) (hn : X < n) (hp : (n+a).Prime) (hρ : ρ ≤ 1)
    (hG : ∀ t, ρ ≤ t → G t = 0) (h₀ : G 0 = 1) :
    channelSum X G n a = 1 := by
  have hlog := log_pos hx
  have hle : X ≤ ((n+a : ℕ) : ℝ) := hn.le.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have hlarge : ρ ≤ log (n+a : ℕ) / log X :=
    hρ.trans ((one_le_div hlog).mpr (log_le_log (zero_lt_one.trans hx) hle))
  unfold channelSum
  rw [hp.divisors, sum_insert (by simp [hp.ne_one.symm]), sum_singleton, hG _ hlarge]
  simp [h₀]

variable {ι I κ : Type*} [Fintype ι] [Fintype I] [Fintype κ]

def tensorWeight (G : ι → ℝ → ℝ) (x : ι → ℝ) : ℝ := ∏ i, G i (x i)

theorem divisorSum_tensor (X : ℝ) (G : ι → ℝ → ℝ) (b : ι → ℕ) (n : ℕ) :
    divisorSum X (tensorWeight G) b n = ∏ i, channelSum X (G i) n (b i) := by
  unfold divisorSum channelSum
  rw [prod_univ_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [divisorCoeff, tensorWeight, prod_mul_distrib]
  rfl

structure TensorData (G : ι → ℝ → ℝ) (ρ : ι → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (G i)
  compact : ∀ i, HasCompactSupport (G i)
  vanish : ∀ i t, ρ i ≤ t → G i t = 0
  flat : ∀ i, deriv (G i) 0 = 0

variable {G : ι → ℝ → ℝ} {ρ : ι → ℝ}

theorem TensorData.support (h : TensorData G ρ) :
    simplexSupport (∑ i, ρ i) (tensorWeight G) := by
  intro x _ hn
  exact sum_le_sum fun i hi => le_of_not_ge fun hle =>
    prod_ne_zero_iff.mp hn i hi (h.vanish i _ hle)

theorem TensorData.contDiff (h : TensorData G ρ) : ContDiff ℝ ∞ (tensorWeight G) := by
  unfold tensorWeight
  apply contDiff_prod
  exact fun i _ => (h.smooth i).comp (contDiff_apply ℝ (fun _ : ι => ℝ) i)

theorem TensorData.compactSupport (h : TensorData G ρ) : HasCompactSupport (tensorWeight G) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi (fun i => (h.compact i : IsCompact (tsupport (G i)))))
  intro x hx i _
  exact subset_tsupport _ (prod_ne_zero_iff.mp hx i (mem_univ _))

def tensorAverage (X : ℝ) (G : ι → ℝ → ℝ) (b : ι → ℕ) (m : Option ℕ) : ℝ :=
  (1/X) * ∑ n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, primeMark m n * ∏ i, channelSum X (G i) n (b i)

theorem tensorAverage_eq (X : ℝ) (G : ι → ℝ → ℝ) (b : ι → ℕ) (m : Option ℕ) :
    tensorAverage X G b m = mixedAverage X (tensorWeight G) b m := by
  simp only [tensorAverage, mixedAverage, divisorSum_tensor]

variable [DecidableEq ι] {B : ℝ → κ → Finset ℕ} {ξ : κ → ℝ}

theorem tendsto_tensor_patterns (hB : Regions B ξ) (color : I → κ)
    (j : ι → I) (m : Option I) (hcover : ∀ x, (∃ i, j i = x) ∨ x ∈ m)
    (hG : TensorData G ρ) (hs : ∑ i, ρ i < 1) (hmark : ∀ x ∈ m, ∑ i, ρ i < 1/2)
    (P : Setoid I → Prop) (hfresh : ∀ p, P p → ∀ x ∈ m, ∀ i, ¬p.r (j i) x) :
    ∃ Φ : SchwartzMap (Frequency ι) ℂ,
      (∀ x, (tensorWeight G x : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x)) ∧
      Tendsto (fun X => ∑ a ∈ Fintype.piFinset (B X ∘ color) with P (Setoid.ker a),
          tensorAverage X G (a ∘ j) (m.map a))
        atTop (𝓝 (∑ p : Setoid I with P p ∧ Preserves color p, patternValue ξ color j Φ p)) := by
  obtain ⟨Φ,hΦ⟩ := real_kernel_representation _ hG.compactSupport hG.contDiff
  refine ⟨Φ,hΦ,?_⟩
  simp only [tensorAverage_eq]
  exact tendsto_mixed_patterns hB color j m hcover hs hmark hG.support
    hG.compactSupport hG.contDiff Φ hΦ P hfresh

end PrimeGapChains
