import ZetaFrequency
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The pole kernel depends only on the partition into fibers. For fibers of size
at most two its denominators have a half-line integral representation. -/

open Finset MeasureTheory
noncomputable section
namespace PrimeGapChains
open LocalFactors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairs (b : ι → ℕ) : Finset ℕ :=
  (univ.image b).filter fun y => #{i | b i = y} = 2

private theorem admissible_partition {b : ι → ℕ} {S : Finset ι} :
    S ∈ admissible univ b ∅ ↔ S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, b i = b j := by
  rw [mem_admissible]
  constructor
  · rintro ⟨hn, _, y, _, hy⟩
    exact ⟨hn, fun i hi j hj => (hy i hi).trans (hy j hj).symm⟩
  · rintro ⟨⟨j, hj⟩, h⟩
    exact ⟨⟨j, hj⟩, subset_univ _, b j, notMem_empty _, fun i hi => h i hi j hj⟩

theorem poleKernel_congr {b b' : ι → ℕ} (h : ∀ i j, b i = b j ↔ b' i = b' j) :
    poleKernel b = poleKernel b' := by
  have he : admissible univ b ∅ = admissible univ b' ∅ := by
    ext S
    simp only [admissible_partition, h]
  funext u
  rw [poleKernel, poleKernel, he]

omit [Fintype ι] in
private theorem one_powerset (i : ι) : ({i} : Finset ι).powerset = {∅, {i}} := by
  simpa [Finset.union_comm] using powerset_insert (∅ : Finset ι) i

omit [Fintype ι] in
private theorem fiber_prod (w : ι → ℂ) (T : Finset ι) (hn : T.Nonempty) (ht : T.card ≤ 2) :
    (∏ S ∈ parts T, (∑ i ∈ S, w i) ^ (-((-1 : ℤ) ^ S.card))) =
      (∏ i ∈ T, w i) * (if T.card = 2 then (∑ i ∈ T, w i)⁻¹ else 1) := by
  rcases ht.eq_or_lt with htwo | hone
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp htwo
    have he : parts ({i, j} : Finset ι) = {{i}, {j}, {i, j}} := by
      ext S
      rw [parts, powerset_insert, one_powerset, image_insert, image_singleton]
      simp only [mem_erase, mem_union, mem_insert, mem_singleton, ne_eq, insert_empty_eq]
      by_cases h : S = ∅
      · simp [h, hn.ne_empty.symm]
      · simp only [h, not_false_eq_true, true_and, false_or]
        tauto
    have hi : ({i} : Finset ι) ≠ {i, j} := by
      intro h
      have hj : j ∈ ({i} : Finset ι) := h.symm ▸ (by simp : j ∈ ({i, j} : Finset ι))
      exact hij (mem_singleton.mp hj).symm
    have hj : ({j} : Finset ι) ≠ {i, j} := by
      intro h
      have hi : i ∈ ({j} : Finset ι) := h.symm ▸ (by simp : i ∈ ({i, j} : Finset ι))
      exact hij (mem_singleton.mp hi)
    rw [he, prod_insert (by simp [hij, hi]), prod_insert (by simpa using hj)]
    simp [hij, mul_assoc]
  · have hpos := card_pos.mpr hn
    obtain ⟨i, rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
    simp [parts, one_powerset]

theorem poleKernel_pairs (b : ι → ℕ) (u : Frequency ι)
    (h : ∀ y ∈ univ.image b, #{i | b i = y} ≤ 2) :
    poleKernel b u = (∏ i, freqWeight u i) *
      ∏ y ∈ pairs b, (∑ i with b i = y, freqWeight u i)⁻¹ := by
  have hd : (↑(univ.image b) : Set ℕ).PairwiseDisjoint
      (fun y => parts (univ.filter fun i => b i = y)) := by
    intro y _ z _ hyz
    apply disjoint_left.mpr
    intro S hy hz
    obtain ⟨⟨i, hi⟩, hs⟩ := mem_parts.mp hy
    exact hyz ((mem_filter.mp (hs hi)).2.symm.trans (mem_filter.mp ((mem_parts.mp hz).2 hi)).2)
  rw [poleKernel, admissible, sdiff_empty, prod_biUnion hd, pairs, prod_filter,
    ← prod_fiberwise_of_maps_to (fun _ => mem_image_of_mem b) (freqWeight u), ← prod_mul_distrib]
  apply prod_congr rfl
  intro y hy
  obtain ⟨i, hi, hiy⟩ := mem_image.mp hy
  exact fiber_prod (freqWeight u) _ ⟨i, mem_filter.mpr ⟨hi, hiy⟩⟩ (h y hy)

omit [DecidableEq ι] in
theorem pair_integral (b : ι → ℕ) (u : Frequency ι) {y : ℕ} (hy : y ∈ pairs b) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(∑ i with b i = y, freqWeight u i) * t)) (Set.Ioi 0) ∧
      (∫ t : ℝ in Set.Ioi 0, Complex.exp (-(∑ i with b i = y, freqWeight u i) * t)) =
        (∑ i with b i = y, freqWeight u i)⁻¹ := by
  have hneg : (-(∑ i with b i = y, freqWeight u i)).re < 0 := by
    simp [Complex.re_sum, freqWeight, (mem_filter.mp hy).2]
  exact ⟨integrableOn_exp_mul_complex_Ioi hneg 0,
    by simpa using integral_exp_mul_complex_Ioi hneg 0⟩

theorem poleKernel_pairs_integral (b : ι → ℕ) (u : Frequency ι)
    (h : ∀ y ∈ univ.image b, #{i | b i = y} ≤ 2) :
    poleKernel b u = (∏ i, freqWeight u i) *
      ∏ y ∈ pairs b, ∫ t : ℝ in Set.Ioi 0, Complex.exp (-(∑ i with b i = y, freqWeight u i) * t) := by
  rw [poleKernel_pairs b u h]
  exact congrArg ((∏ i, freqWeight u i) * ·) (prod_congr rfl fun _ hy => (pair_integral b u hy).2.symm)

end PrimeGapChains
end
