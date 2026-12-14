import SchwartzTail
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv

/-! Repeated negative coordinate derivatives of the Fourier kernel representation. -/

open MeasureTheory Finset Real Filter
open scoped Topology
noncomputable section

namespace PrimeGapChains

variable {ι : Type*} [Fintype ι]

def iterNeg [DecidableEq ι] : List ι → ((ι → ℝ) → ℂ) → (ι → ℝ) → ℂ
  | [], F, x => F x
  | i :: l, F, x => -deriv (fun t : ℝ => iterNeg l F (x + t • Pi.single i 1)) 0

def listWeight (l : List ι) (u : Frequency ι) : ℂ := (l.map (freqWeight u)).prod

omit [Fintype ι] in
theorem continuous_listWeight (l : List ι) : Continuous (listWeight l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    change Continuous (fun u => freqWeight u i * listWeight l u)
    exact Continuous.mul (by unfold freqWeight; fun_prop) ih

theorem norm_listWeight (l : List ι) (u : Frequency ι) :
    ‖listWeight l u‖ ≤ (1 + 2 * π) ^ l.length * (1 + ‖u‖) ^ l.length := by
  induction l with
  | nil => simp [listWeight]
  | cons i l ih =>
    have hi : ‖freqWeight u i‖ ≤ (1 + 2 * π) * (1 + ‖u‖) := by
      have hu : |u i| ≤ ‖u‖ := by simpa using PiLp.norm_apply_le u i
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
      linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * π), norm_nonneg u, pi_pos]
    change ‖freqWeight u i * listWeight l u‖ ≤ _
    rw [norm_mul, List.length_cons, pow_succ, pow_succ]
    exact (mul_le_mul hi ih (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem listWeight_integrable (Φ : SchwartzMap (Frequency ι) ℂ) (l : List ι) :
    Integrable (fun u => Φ u * listWeight l u) :=
  schwartz_mul_integrable Φ l.length (continuous_listWeight l).measurable (norm_listWeight l)

theorem norm_kernel_at (u : Frequency ι) (x : ι → ℝ) :
    ‖kernel u (WithLp.toLp 2 x)‖ = exp (-(∑ i, x i)) := by
  rw [kernel, Complex.norm_exp, Complex.neg_re, Complex.re_sum]
  simp [freqWeight, Complex.mul_re]

theorem kernel_continuous_left (x : ι → ℝ) :
    Continuous (fun u : Frequency ι => kernel u (WithLp.toLp 2 x)) := by
  unfold kernel freqWeight
  fun_prop

theorem listWeight_kernel_integrable (Φ : SchwartzMap (Frequency ι) ℂ) (l : List ι)
    (x : ι → ℝ) :
    Integrable (fun u => Φ u * listWeight l u * kernel u (WithLp.toLp 2 x)) := by
  refine ((listWeight_integrable Φ l).norm.mul_const (exp (-(∑ i, x i)))).mono'
    ((listWeight_integrable Φ l).aestronglyMeasurable.mul
      (kernel_continuous_left x).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun u => by rw [norm_mul, norm_kernel_at]

variable [DecidableEq ι]

theorem kernel_shift (u : Frequency ι) (x : ι → ℝ) (i : ι) (t : ℝ) :
    kernel u (WithLp.toLp 2 (x + t • Pi.single i 1)) =
      kernel u (WithLp.toLp 2 x) * Complex.exp (-(freqWeight u i) * t) := by
  rw [kernel, kernel, ← Complex.exp_add]
  apply congrArg Complex.exp
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul, mul_add, sum_add_distrib, neg_add, neg_mul]
  apply congrArg₂ (· + ·) rfl
  apply congrArg Neg.neg
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

theorem kernel_shift_deriv (u : Frequency ι) (x : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun r : ℝ => kernel u (WithLp.toLp 2 (x + r • Pi.single i 1)))
      (-freqWeight u i * kernel u (WithLp.toLp 2 (x + t • Pi.single i 1))) t := by
  have h := (((hasDerivAt_id' (t : ℂ)).const_mul (-freqWeight u i)).cexp.comp_ofReal).const_mul
    (kernel u (WithLp.toLp 2 x))
  simp_rw [kernel_shift]
  convert h using 1
  ring

private theorem kernel_shift_norm_le (u : Frequency ι) (x : ι → ℝ) (i : ι) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    ‖kernel u (WithLp.toLp 2 (x + t • Pi.single i 1))‖ ≤ exp (-(∑ j, x j)) * exp 1 := by
  rw [kernel_shift, norm_mul, norm_kernel_at, Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [exp_le_exp]
  simpa [freqWeight, Complex.mul_re] using (neg_le.mpr ht.1.le : -t ≤ (1 : ℝ))

private theorem integral_shift_deriv (Φ : SchwartzMap (Frequency ι) ℂ) (x : ι → ℝ)
    (l : List ι) (i : ι) :
    HasDerivAt (fun t : ℝ => ∫ u, Φ u * listWeight l u *
      kernel u (WithLp.toLp 2 (x + t • Pi.single i 1)))
      (-(∫ u, Φ u * listWeight (i :: l) u * kernel u (WithLp.toLp 2 x))) 0 := by
  let y := fun t : ℝ => x + t • Pi.single i 1
  let G := fun (t : ℝ) (u : Frequency ι) => Φ u * listWeight l u * kernel u (WithLp.toLp 2 (y t))
  let G' := fun (t : ℝ) (u : Frequency ι) =>
    -(Φ u * listWeight (i :: l) u * kernel u (WithLp.toLp 2 (y t)))
  let B := fun u => ‖Φ u * listWeight (i :: l) u‖ * (exp (-(∑ j, x j)) * exp 1)
  have hG (t) : Integrable (G t) := listWeight_kernel_integrable Φ l (y t)
  have hG' (t) : Integrable (G' t) := (listWeight_kernel_integrable Φ (i :: l) (y t)).neg
  have hB : Integrable B := (listWeight_integrable Φ (i :: l)).norm.mul_const _
  have hb (u : Frequency ι) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : ‖G' t u‖ ≤ B u := by
    unfold G'
    rw [norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_left (kernel_shift_norm_le u x i ht) (norm_nonneg _)
  have hd (u : Frequency ι) (t : ℝ) : HasDerivAt (fun r => G r u) (G' t u) t := by
    have h := (kernel_shift_deriv u x i t).const_mul (Φ u * listWeight l u)
    have he : G' t u = Φ u * listWeight l u *
        (-freqWeight u i * kernel u (WithLp.toLp 2 (y t))) := by
      change -(Φ u * (freqWeight u i * listWeight l u) * kernel u (WithLp.toLp 2 (y t))) = _
      ring
    rw [he]
    exact h
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := G') (x₀ := (0 : ℝ)) (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun t => (hG t).aestronglyMeasurable) (hG 0)
    (hG' 0).aestronglyMeasurable (Eventually.of_forall hb) hB
    (Eventually.of_forall fun u t _ => hd u t)).2
  have he : (∫ u, G' 0 u) = -(∫ u, Φ u * listWeight (i :: l) u * kernel u (WithLp.toLp 2 x)) := by
    simp only [G', y, zero_smul, add_zero, integral_neg]
  rw [he] at h
  exact h

theorem iterNeg_integral {F : (ι → ℝ) → ℂ} {Φ : SchwartzMap (Frequency ι) ℂ}
    (hF : ∀ x, F x = ∫ u, Φ u * kernel u (WithLp.toLp 2 x)) (l : List ι) (x : ι → ℝ) :
    iterNeg l F x = ∫ u, Φ u * (l.map (freqWeight u)).prod * kernel u (WithLp.toLp 2 x) := by
  induction l generalizing x with
  | nil => simp [iterNeg, hF]
  | cons i l ih =>
    rw [iterNeg]
    simp_rw [ih]
    exact congrArg Neg.neg (integral_shift_deriv Φ x l i).deriv |>.trans (neg_neg _)

theorem iterNeg_integral_nodup {F : (ι → ℝ) → ℂ} {Φ : SchwartzMap (Frequency ι) ℂ}
    (hF : ∀ x, F x = ∫ u, Φ u * kernel u (WithLp.toLp 2 x)) {l : List ι}
    (hl : l.Nodup) (x : ι → ℝ) :
    iterNeg l F x = ∫ u, Φ u * (∏ i ∈ l.toFinset, freqWeight u i) * kernel u (WithLp.toLp 2 x) := by
  simp_rw [List.prod_toFinset _ hl]
  exact iterNeg_integral hF l x

end PrimeGapChains
