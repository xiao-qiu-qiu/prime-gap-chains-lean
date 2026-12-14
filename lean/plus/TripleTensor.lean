import TripleCRT

open Filter Finset Real
open scoped Classical Topology
noncomputable section
namespace PrimeGapChains

variable {ι : Type*} [Fintype ι] {G : ι → ℝ → ℝ} {ρ : ι → ℝ}

def tripleTensor (X : ℝ) (G : ι → ℝ → ℝ) (b : ι → ℕ) (a : ℕ) :=
  1 / X * ∑ z ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, (∏ i, channelSum X (G i) z (b i)) *
    (tripleCount X (z+a) - tripleDensity X)

private def rectDivisors (X : ℝ) (ρ : ι → ℝ) :=
  (divisorBox ι X (∑ i, ρ i)).filter fun d => ∀ i, (d i : ℝ) ≤ X ^ ρ i

private theorem rectDivisors_card {X : ℝ} (hx : 1 < X) (ρ : ι → ℝ) :
    ((rectDivisors X ρ).card : ℝ) ≤ X ^ ∑ i, ρ i := by
  have hsub : rectDivisors X ρ ⊆ Fintype.piFinset (fun i => Icc 1 ⌊X ^ ρ i⌋₊) := by
    intro d hd
    obtain ⟨hD,h⟩ := mem_filter.mp hd
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero ((mem_divisorBox.mp hD).1 i).ne_zero,
      Nat.le_floor (h i)⟩
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  rw [Fintype.card_piFinset, Nat.cast_prod, rpow_sum_of_pos (zero_lt_one.trans hx)]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  have := zero_lt_one.trans hx
  exact Nat.floor_le (by positivity)

private theorem sum_rectDivisors {X : ℝ} (hx : 1 < X) (hG : TensorData G ρ)
    (b : ι → ℕ) {z : ℕ} (hz : 0 < z) :
    (∏ i, channelSum X (G i) z (b i)) = ∑ d ∈ rectDivisors X ρ,
      if DivisorSystem univ d b z then divisorCoeff X (tensorWeight G) d else 0 := by
  rw [← divisorSum_tensor, divisorSum_box hx hG.support b hz]
  symm
  apply sum_subset (filter_subset _ _)
  intro d hd hnot
  split
  · by_contra hne
    have hf := (mul_ne_zero_iff.mp hne).2
    apply hnot
    refine mem_filter.mpr ⟨hd, fun i => ?_⟩
    have hp : 0 < (d i : ℝ) := Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero ((mem_divisorBox.mp hd).1 i).ne_zero)
    have h := lt_of_not_ge (fun h => prod_ne_zero_iff.mp hf i (mem_univ i) (hG.vanish i _ h))
    rw [← log_le_log_iff hp (rpow_pos_of_pos (zero_lt_one.trans hx) _),
      log_rpow (zero_lt_one.trans hx)]
    exact (div_le_iff₀ (log_pos hx)).mp h.le
  · rfl

private theorem tripleTensor_expand {X : ℝ} (hx : 1 < X) (hG : TensorData G ρ)
    (b : ι → ℕ) (a : ℕ) :
    tripleTensor X G b a = 1 / X * ∑ d ∈ rectDivisors X ρ,
      divisorCoeff X (tensorWeight G) d *
        ∑ z ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, (if DivisorSystem univ d b z then
          tripleCount X (z+a) - tripleDensity X else 0) := by
  unfold tripleTensor
  apply congrArg (fun t : ℝ => 1 / X * t)
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_rectDivisors hx hG b (Nat.zero_le _ |>.trans_lt (mem_Ioc.mp hz).1),sum_mul]
  refine sum_congr rfl fun d _ => ?_
  split <;> simp

theorem tripleTensor_bound (hG : TensorData G ρ) (hr : ∀ i, ρ i ≤ 0.16)
    (hs : (∑ i, ρ i) ≤ 0.4660005) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 < X → ∀ (b : ι → ℕ) (a : ℕ),
      |tripleTensor X G b a| ≤ C / X ^ (0.001 : ℝ) := by
  obtain ⟨M, hM⟩ := hG.compactSupport.exists_bound_of_continuous hG.contDiff.continuous
  let U := max 1 M
  have hu : 0 < U := zero_lt_one.trans_le (le_max_left _ _)
  have hf (x) : |tensorWeight G x| ≤ U := (hM x).trans (le_max_right _ _)
  refine ⟨2 * U, by positivity, ?_⟩
  intro X hx b a
  have hx0 := zero_lt_one.trans hx
  let D := rectDivisors X ρ
  have h (d : ι → ℕ) (hd : d ∈ D) :
      |divisorCoeff X (tensorWeight G) d *
        ∑ z ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, (if DivisorSystem univ d b z then
          tripleCount X (z+a) - tripleDensity X else 0)| ≤ U * (2 * X ^ (0.532257 : ℝ)) := by
    obtain ⟨hD,hv⟩ := mem_filter.mp hd
    rw [abs_mul]
    apply mul_le_mul (coeff_bound hf hD) _ (abs_nonneg _) hu.le
    refine (triple_CRT b a (fun i => Nat.pos_of_ne_zero ((mem_divisorBox.mp hD).1 i).ne_zero)
      (fun i => (hv i).trans_lt (rpow_lt_rpow_of_exponent_lt hx ((hr i).trans_lt (by norm_num))))).trans ?_
    exact mul_le_mul_of_nonneg_left (card_triples_le hx) (by norm_num)
  rw [tripleTensor_expand hx hG, abs_mul, abs_of_pos (by positivity : 0 < 1 / X)]
  apply (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum h))
    (by positivity : 0 ≤ 1 / X)).trans
  rw [sum_const,nsmul_eq_mul]
  have hd := (rectDivisors_card hx ρ).trans (rpow_le_rpow_of_exponent_le hx.le hs)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity))
    (by positivity : 0 ≤ 1 / X)).trans
  calc
    _ = 2 * U * X ^ ((0.4660005 : ℝ) + 0.532257) / X := by rw [rpow_add hx0]; ring
    _ ≤ 2 * U * X ^ ((1 : ℝ) - 0.001) / X := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hx.le (by norm_num)) (by positivity)) hx0.le
    _ = _ := by rw [rpow_sub hx0, rpow_one]; field_simp

theorem tripleTensor_sum_zero {κ I : Type*} [Fintype I] {B : ℝ → κ → Finset ℕ} {ξ : κ → ℝ}
    (hB : Regions B ξ) (color : I → κ) (j : ι → I) (a : I) (P : (I → ℕ) → Prop)
    (hG : TensorData G ρ) (hr : ∀ i, ρ i ≤ 0.16) (hs : (∑ i, ρ i) ≤ 0.4660005) :
    Tendsto (fun X => ∑ v ∈ Fintype.piFinset (B X ∘ color) with P v,
      tripleTensor X G (v ∘ j) (v a)) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := tripleTensor_bound hG hr hs
  have hv := tendsto_finsetProd univ (fun i _ => hB.size (color i))
  have hl : Tendsto (fun X : ℝ => log X ^ Fintype.card I / X ^ (0.001 : ℝ)) atTop (𝓝 0) := by
    simpa only [rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((Fintype.card I) : ℝ)
        (by norm_num : (0 : ℝ) < 0.001)).tendsto_div_nhds_zero
  have hzero := (hv.mul hl).mul_const C
  rw [mul_zero,zero_mul] at hzero
  apply squeeze_zero_norm' _ hzero
  filter_upwards [eventually_gt_atTop 1] with X hx
  have hx0 := zero_lt_one.trans hx
  have hlog := log_pos hx
  rw [Real.norm_eq_abs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun v _ => h X hx (v ∘ j) (v a))).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _))
    (by positivity : 0 ≤ C / X ^ (0.001 : ℝ))).trans_eq
  rw [Fintype.card_piFinset,Nat.cast_prod,prod_div_distrib,prod_const,card_univ]
  simp only [Function.comp_apply]
  field_simp

end PrimeGapChains
