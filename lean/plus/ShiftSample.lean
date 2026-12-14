import ShiftSampleCount
import PairCalibration

open Filter Finset Real Function
open scoped Classical Topology
noncomputable section
namespace PrimeGapChains

namespace ShiftSample

variable {J κ : Type} [Fintype J] [DecidableEq J] [Fintype κ]
    {G : J → ℝ → ℝ} {b : J → ℝ} {d r s : J → ℕ}
    {B : ℝ → κ → Finset ℕ} {ξ : κ → ℝ}

omit [Fintype J] [DecidableEq J] in
private theorem blocks_data (hG : TensorData G b) :
    TensorData (blocks r s G) (blocks r s b) := by
  constructor
  · rintro (i|i) <;> exact hG.smooth _
  · rintro (i|i) <;> exact hG.compact _
  · rintro (i|i) <;> exact hG.vanish _
  · rintro (i|i) <;> exact hG.flat _

private theorem blocks_support (hG : TensorData G b) (hb : ∀ i, 0 < b i)
    (hs : 2 * (∑ i, (d i : ℝ) * b i) < 0.0000005)
    (hr : r ∈ degreeBox d) (ht : s ∈ degreeBox d) :
    simplexSupport 0.0000005 (tensorWeight (blocks r s G)) := by
  have hle (l : J → ℕ) (hl : l ∈ degreeBox d) :
      (∑ i, (l i : ℝ) * b i) ≤ ∑ i, (d i : ℝ) * b i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_degreeBox.mp hl i)) (hb i).le
  intro x hx hne
  apply ((blocks_data hG).support x hx hne).trans
  simp only [Fintype.sum_sum_type, blocks, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma,
    sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  linarith [hle r hr, hle s ht]

theorem uniform_from_shift (h : SiftShiftEstimate) (hB : Regions B ξ)
    (hG : TensorData G b) (hb : ∀ i, 0 < b i)
    (hs : 2 * (∑ i, (d i : ℝ) * b i) < 0.0000005)
    (hr : r ∈ degreeBox d) (ht : s ∈ degreeBox d) (color : J → κ) (k : κ) :
    ∀ᶠ C : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      UniformError X (log X ^ C) (B X) k color G r s := by
  obtain ⟨H,hH,hbound⟩ := hB.bounded
  have hdata := blocks_data (r := r) (s := s) hG
  obtain ⟨M,hM⟩ := hdata.compactSupport.exists_bound_of_continuous hdata.contDiff.continuous
  obtain ⟨C₀,hC₀⟩ := h (Slot r ⊕ Slot s) (exponent r s) H (max 1 M) hH (by positivity)
  filter_upwards [eventually_ge_atTop C₀] with C hC
  filter_upwards [hC₀ C hC, eventually_all.mpr hbound] with X hX hU
  intro p hp l hl v hv
  obtain ⟨hp,hi⟩ := mem_filter.mp hp
  have hp' (i) := hU k (p i) (Fintype.mem_piFinset.mp hp i)
  have haux (j : J → ℕ) (f : Slot j → ℕ) (hf : f ∈ paths color (B X) p j) (i : Slot j) :
      (f i : ℝ) ≤ H * log X ∧ f i ≠ p true := by
    obtain ⟨hu,hn⟩ := mem_sdiff.mp (Fintype.mem_piFinset.mp (mem_filter.mp hf).1 i)
    exact ⟨hU _ _ hu, fun he => hn (mem_image.mpr ⟨true,mem_univ _,he.symm⟩)⟩
  exact hX _ _ (Sum.elim l v) _ (hp' false) (hp' true) (hi.ne (by decide))
    (Sum.rec (fun i => (haux r l hl i).1) (fun i => (haux s v hv i).1))
    (Sum.rec (fun i => (haux r l hl i).2) (fun i => (haux s v hv i).2))
    (blocks_support hG hb hs hr ht) (fun t => (hM t).trans (le_max_right _ _))

theorem residual_small (h : SiftShiftEstimate) (hB : Regions B ξ)
    (hG : TensorData G b) (hb : ∀ i, 0 < b i)
    (hs : 2 * (∑ i, (d i : ℝ) * b i) < 0.0000005)
    (color : J → κ) (c : (J → ℕ) → ℝ) (k : κ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop,
      let w := log X ^ C
      chenResidual w X (pairSample X (B X k)) pairValue
        (pairWeight color (B X) G d c w X) (pairMass color (B X) G d c k w X) ≤ η := by
  have hsim : ∀ᶠ C : ℕ in atTop, ∀ r ∈ degreeBox d, ∀ s ∈ degreeBox d,
      ∀ᶠ X : ℝ in atTop, UniformError X (log X ^ C) (B X) k color G r s :=
    (eventually_all_finset _).mpr fun r hr => (eventually_all_finset _).mpr fun s ht =>
      uniform_from_shift h hB hG hb hs hr ht color k
  obtain ⟨C,hC,hlim⟩ := ((eventually_ge_atTop 2).and hsim).exists
  have ht := tendsto_finsetSum (degreeBox d) (fun r hr =>
    tendsto_finsetSum (degreeBox d) fun s hx =>
      (cross_zero (w := fun X => log X ^ C) hB (hlim r hr s hx)).const_mul
        |normalized c r * normalized c s|)
  simp only [mul_zero, sum_const_zero] at ht
  refine ⟨C,hC,fun η hη => ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hη)] with X hx
  exact (residual_degrees color (B X) G d c k (log X ^ C) X).trans hx.le

end ShiftSample

/-- The same pre-sieving exponent works for all tolerances after the finite
degree expansion and summation over both distinguished shifts. -/
theorem pairDistribution_of_shift (h : SiftShiftEstimate) : PairDistribution := by
  intro κ _ _ ξ Λ ε B hB t hs k c
  exact ShiftSample.residual_small h hB t.tensor t.regional.b_pos hs Prod.fst c k

end PrimeGapChains
