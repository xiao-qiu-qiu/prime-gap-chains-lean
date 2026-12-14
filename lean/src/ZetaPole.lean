import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Extracting zeta poles in a finite product with exponents of both signs. -/

open Filter Finset
open scoped Topology

namespace PrimeGapChains

/-- Both inequalities use a common radius and constant in the complex plane. -/
def ZetaPoleBounds (C ρ : ℝ) : Prop :=
  ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ →
    ‖z * riemannZeta (1 + z) - 1‖ ≤ C * ‖z‖ ∧
    ‖(z * riemannZeta (1 + z))⁻¹ - 1‖ ≤ C * ‖z‖

theorem exists_zetaPoleBounds : ∃ C : ℝ, 0 < C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ZetaPoleBounds C ρ := by
  have h := differentiable_riemannZeta₁.differentiableAt (x := 1)
  obtain ⟨A, hA, ha⟩ := h.isBigO_sub.exists_pos
  obtain ⟨B, hB, hb⟩ := (h.inv (by simp)).isBigO_sub.exists_pos
  obtain ⟨ρ, hρ, hr⟩ := Metric.eventually_nhds_iff.mp (ha.bound.and hb.bound)
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ρ, hρ, ?_⟩
  intro z hz hsmall
  have hne : 1 + z ≠ (1 : ℂ) := by simpa using hz
  have he : z * riemannZeta (1 + z) = riemannZeta₁ (1 + z) := by
    rw [riemannZeta_eq_inv_sub_mul hne, add_sub_cancel_left, mul_inv_cancel_left₀ hz]
  have hv := hr (y := 1 + z) (by simpa only [dist_eq_norm, add_sub_cancel_left] using hsmall)
  simp only [Pi.inv_apply, riemannZeta₁_one, inv_one, add_sub_cancel_left] at hv
  rw [he]
  exact ⟨hv.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    hv.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

variable {ι : Type*} {C ρ : ℝ}

/-- Restricting the sum of the arguments keeps the product error linear. -/
theorem ZetaPoleBounds.prod_error (h : ZetaPoleBounds C ρ) (hC : 0 < C)
    (I : Finset ι) (z : ι → ℂ) (e : ι → ℤ)
    (he : ∀ i ∈ I, e i = 1 ∨ e i = -1)
    (hz : ∀ i ∈ I, z i ≠ 0 ∧ ‖z i‖ < ρ) (hs : C * ∑ i ∈ I, ‖z i‖ ≤ 1 / 2) :
    ‖(∏ i ∈ I, (z i * riemannZeta (1 + z i)) ^ e i) - 1‖ ≤ 2 * (C * ∑ i ∈ I, ‖z i‖) := by
  let f (i : ι) := (z i * riemannZeta (1 + z i)) ^ e i
  have hf (i : ι) (hi : i ∈ I) : ‖f i - 1‖ ≤ C * ‖z i‖ := by
    obtain ⟨ha, hb⟩ := h (z i) (hz i hi).1 (hz i hi).2
    rcases he i hi with hpos | hneg
    · simpa [f, hpos] using ha
    · simpa [f, hneg] using hb
  have ht := I.norm_prod_one_add_sub_one_le (fun i => f i - 1)
  simp only [add_sub_cancel] at ht
  let u := C * ∑ i ∈ I, ‖z i‖
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 1 / 2 := hs
  have hsum : ∑ i ∈ I, ‖f i - 1‖ ≤ u := by
    unfold u
    rw [mul_sum]
    exact sum_le_sum hf
  refine ht.trans ((sub_le_sub (Real.exp_le_exp.mpr hsum) le_rfl).trans ?_)
  have hbound := Real.exp_bound_div_one_sub_of_interval hu (by linarith)
  refine (sub_le_sub hbound le_rfl).trans ?_
  change 1 / (1 - u) - 1 ≤ 2 * u
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith : 0 < 1 - u)]
  nlinarith

/-- Extract the powers of the scale and of the frequencies, leaving a relative error. -/
theorem ZetaPoleBounds.extract (h : ZetaPoleBounds C ρ) (hC : 0 < C)
    (I : Finset ι) (w : ι → ℂ) (e : ι → ℤ) {L : ℂ} (hL : L ≠ 0)
    (he : ∀ i ∈ I, e i = 1 ∨ e i = -1)
    (hw : ∀ i ∈ I, w i ≠ 0 ∧ ‖w i / L‖ < ρ) (hs : C * ∑ i ∈ I, ‖w i / L‖ ≤ 1 / 2) :
    ∃ E : ℂ, ‖E‖ ≤ 2 * (C * ∑ i ∈ I, ‖w i / L‖) ∧
      (∏ i ∈ I, riemannZeta (1 + w i / L) ^ e i) =
        L ^ (∑ i ∈ I, e i) * (1 + E) * ∏ i ∈ I, w i ^ (-e i) := by
  let z (i : ι) := w i / L
  let f (i : ι) := z i * riemannZeta (1 + z i)
  have hz (i) (hi : i ∈ I) : z i ≠ 0 ∧ ‖z i‖ < ρ :=
    ⟨div_ne_zero (hw i hi).1 hL, (hw i hi).2⟩
  refine ⟨(∏ i ∈ I, f i ^ e i) - 1, h.prod_error hC I z e he hz hs, ?_⟩
  have hp : L ^ (∑ i ∈ I, e i) = ∏ i ∈ I, L ^ e i := by
    classical
    clear hs hw he hz
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih => rw [sum_insert hi, prod_insert hi, zpow_add₀ hL, ih]
  rw [add_sub_cancel, hp, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hwi := (hw i hi).1
  have hfactor : L * f i = w i * riemannZeta (1 + w i / L) := by
    unfold f z
    rw [← mul_assoc, mul_div_cancel₀ _ hL]
  rcases he i hi with hpos | hneg
  · rw [hpos, zpow_one, zpow_one, zpow_one, hfactor, zpow_neg, zpow_one]
    field_simp
  · rw [hneg, neg_neg, zpow_one, zpow_neg, zpow_neg, zpow_neg, zpow_one, zpow_one, zpow_one,
      ← mul_inv, hfactor, mul_inv]
    field_simp

end PrimeGapChains
