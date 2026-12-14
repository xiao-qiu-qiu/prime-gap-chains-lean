import DivisorSum

open Finset Filter Real AnalyticNumberTheory.PrimeDistribution
open scoped Classical
noncomputable section
namespace PrimeGapChains

variable {ι : Type*} [Fintype ι]

def densitySum (X s : ℝ) (F : (ι → ℝ) → ℝ) (b : ι → ℕ) : ℝ :=
  ∑ d ∈ divisorBox ι X s, divisorCoeff X F d *
    (if ShiftCompatible univ d b then (1:ℝ) / univ.lcm d else 0)

def markedDensitySum (X s : ℝ) (F : (ι → ℝ) → ℝ) (b : ι → ℕ) (a : ℕ) : ℝ :=
  ∑ d ∈ divisorBox ι X s, divisorCoeff X F d *
    (if MarkCompatible univ d b a then (1:ℝ) / (univ.lcm d).totient else 0)

theorem divisorSum_count {X s : ℝ} {F : (ι → ℝ) → ℝ} (hx : 1 < X)
    (hs : simplexSupport s F) (b : ι → ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ m ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊ with P m, divisorSum X F b m) =
      ∑ d ∈ divisorBox ι X s, divisorCoeff X F d *
        (#{m ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊ | DivisorSystem univ d b m ∧ P m} : ℝ) := by
  have he : ∀ m ∈ (Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter P, divisorSum X F b m =
      ∑ d ∈ divisorBox ι X s, if DivisorSystem univ d b m then divisorCoeff X F d else 0 := by
    intro m hm
    exact divisorSum_box hx hs b (Nat.zero_le _ |>.trans_lt (mem_Ioc.mp (mem_filter.mp hm).1).1)
  rw [sum_congr rfl he, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter,filter_filter,sum_const,nsmul_eq_mul,mul_comm]
  simp only [and_comm]

private theorem coeff_error {X s M : ℝ} {F : (ι → ℝ) → ℝ}
    (hF : ∀ x, |F x| ≤ M) (G J : (ι → ℕ) → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |t * (∑ d ∈ divisorBox ι X s, divisorCoeff X F d * G d) -
      t * (∑ d ∈ divisorBox ι X s, divisorCoeff X F d * J d)| ≤
      M * (t * ∑ d ∈ divisorBox ι X s, |G d - J d|) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg ht,← sum_sub_distrib,mul_left_comm M t]
  apply mul_le_mul_of_nonneg_left _ ht
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (coeff_bound hF hd) (abs_nonneg _)

theorem plain_reduction (A : ℕ) {s M : ℝ} (hs : s < 1) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (F : (ι → ℝ) → ℝ) (b : ι → ℕ),
      simplexSupport s F → (∀ x, |F x| ≤ M) →
      |(1/X) * (∑ m ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, divisorSum X F b m) - densitySum X s F b| ≤
        C / log X ^ A := by
  obtain ⟨C,hC,h⟩ := plain_tuple_error ι A hs
  refine ⟨M*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with X he hx
  intro F b hf hF
  have hx₀ := zero_lt_one.trans hx
  have hc : (∑ m ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, divisorSum X F b m) =
      ∑ d ∈ divisorBox ι X s, divisorCoeff X F d * tupleCount X d b := by
    simpa [tupleCount] using divisorSum_count hx hf b (fun _ => True)
  have hm : densitySum X s F b = (1/X) *
      ∑ d ∈ divisorBox ι X s, divisorCoeff X F d * tupleMain X d b := by
    rw [densitySum, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    unfold tupleMain
    split
    · field_simp
    · simp
  rw [hc,hm,mul_div_assoc]
  refine (coeff_error hF _ _ (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_left (he _ b (fun _ hd => (mem_divisorBox.mp hd).1)
    (fun _ hd => (mem_divisorBox.mp hd).2)) hM.le

theorem marked_reduction (A : ℕ) {s H M : ℝ} (hs : 0 < s) (hs' : s < 1 / 2)
    (hH : 0 ≤ H) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (F : (ι → ℝ) → ℝ) (b : ι → ℕ) (a : ℕ),
      (a : ℝ) ≤ H * log X → simplexSupport s F → (∀ x, |F x| ≤ M) →
      |log X / X * (∑ m ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊ with (m+a).Prime, divisorSum X F b m) -
        mainTerm X * markedDensitySum X s F b a| ≤ C / log X ^ A := by
  obtain ⟨C,hC,h⟩ := marked_tuple_error ι A hs hs' hH
  refine ⟨M*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with X he hx
  intro F b a ha hf hF
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  have hm : mainTerm X * markedDensitySum X s F b a = log X / X *
      ∑ d ∈ divisorBox ι X s, divisorCoeff X F d * markedTupleMain X d b a := by
    rw [markedDensitySum, mul_sum, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    unfold markedTupleMain mainTerm
    split <;> ring
  rw [divisorSum_count hx hf b (fun m => (m+a).Prime),hm,mul_div_assoc]
  refine (coeff_error hF (fun d => markedTupleCount X d b a)
    (fun d => markedTupleMain X d b a) (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_left (he _ b a ha (fun _ hd => (mem_divisorBox.mp hd).1)
    (fun _ hd => (mem_divisorBox.mp hd).2)) hM.le

end PrimeGapChains
