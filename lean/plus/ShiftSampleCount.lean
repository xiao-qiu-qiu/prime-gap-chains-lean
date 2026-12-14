import ShiftSampleExpansion

open Finset Function Filter Real
open scoped Classical Topology
noncomputable section
namespace PrimeGapChains.ShiftSample

variable {J κ : Type} [Fintype J] [DecidableEq J]
    {B : ℝ → κ → Finset ℕ} {ξ : κ → ℝ}

def shiftVolume {I : Type} [Fintype I] [DecidableEq I] (B : κ → Finset ℕ) (color : I → κ) : ℝ :=
  ((Fintype.piFinset (B ∘ color)).card : ℝ)

theorem volume_limit {I : Type} [Fintype I] [DecidableEq I] (hB : Regions B ξ) (color : I → κ) :
    Tendsto (fun X => shiftVolume (B X) color / log X ^ Fintype.card I)
      atTop (𝓝 (∏ i, ξ (color i))) := by
  have h := tendsto_finsetProd univ (fun i _ => hB.size (color i))
  simpa only [shiftVolume,Fintype.card_piFinset,Nat.cast_prod,comp_apply,
    prod_div_distrib,prod_const,card_univ] using h

def exponent (r s : J → ℕ) :=
  Fintype.card Bool + Fintype.card (Slot r) + Fintype.card (Slot s) + 1

def errorVolume (X : ℝ) (B : κ → Finset ℕ) (k : κ) (color : J → κ) (r s : J → ℕ) :=
  shiftVolume B (fun _ : Bool => k) * (shiftVolume B (fun i : Slot r => color i.1) *
    (shiftVolume B (fun i : Slot s => color i.1) * (1 / log X ^ exponent r s)))

theorem errorVolume_limit (hB : Regions B ξ) (k : κ) (color : J → κ) (r s : J → ℕ) :
    Tendsto (fun X => errorVolume X (B X) k color r s) atTop (𝓝 0) := by
  have h := (((volume_limit hB (fun _ : Bool => k)).mul
    (volume_limit hB (fun i : Slot r => color i.1))).mul
      (volume_limit hB (fun i : Slot s => color i.1))).mul tendsto_log_atTop.inv_tendsto_atTop
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with X
  unfold errorVolume exponent
  simp only [pow_add,pow_one,div_eq_mul_inv,mul_inv,Pi.inv_apply]
  ring

def shiftTerm (X w : ℝ) (p : Bool → ℕ) (G : J → ℝ → ℝ)
    {r s : J → ℕ} (l : Slot r → ℕ) (v : Slot s → ℕ) :=
  siftDefectNorm X w (p false) (p true)
    (divisorSum X (tensorWeight (blocks r s G)) (Sum.elim l v))

def UniformError (X w : ℝ) (B : κ → Finset ℕ) (k : κ) (color : J → κ)
    (G : J → ℝ → ℝ) (r s : J → ℕ) : Prop :=
  ∀ p ∈ pairs (B k), ∀ l ∈ paths color B p r, ∀ v ∈ paths color B p s,
    shiftTerm X w p G l v ≤ 1 / log X ^ exponent r s

private theorem paths_card (B : κ → Finset ℕ) (color : J → κ) (p : Bool → ℕ) (r : J → ℕ) :
    ((paths color B p r).card : ℝ) ≤ shiftVolume B (fun i : Slot r => color i.1) := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro l hl
  exact Fintype.mem_piFinset.mpr fun i =>
    (mem_sdiff.mp (Fintype.mem_piFinset.mp (mem_filter.mp hl).1 i)).1

theorem total_error_bound {X w : ℝ} {U : κ → Finset ℕ} {k : κ} {color : J → κ}
    {G : J → ℝ → ℝ} {r s : J → ℕ} (hx : 1 < X) (h : UniformError X w U k color G r s) :
    (∑ p ∈ pairs (U k), crossNorm X w color U G p r s) ≤ errorVolume X U k color r s := by
  have hl := log_pos hx
  have hv (j : J → ℕ) : 0 ≤ shiftVolume U (fun i : Slot j => color i.1) := Nat.cast_nonneg _
  have hsum {I : Type} (S : Finset I) (f : I → ℝ) {A M : ℝ} (ha : 0 ≤ A)
      (hc : (S.card : ℝ) ≤ M) (hf : ∀ i ∈ S, f i ≤ A) :
      ∑ i ∈ S, f i ≤ M * A := by
    apply (sum_le_sum hf).trans
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc ha
  unfold errorVolume
  refine hsum _ _ (mul_nonneg (hv _) (mul_nonneg (hv _) (by positivity)))
    (Nat.cast_le.mpr (card_filter_le (Fintype.piFinset fun _ : Bool => U k) Injective)) fun p hp => ?_
  unfold crossNorm
  refine hsum _ _ (mul_nonneg (hv _) (by positivity)) (paths_card U color p r) fun l hL => ?_
  exact hsum _ _ (by positivity) (paths_card U color p s) (h p hp l hL)

theorem cross_zero {w : ℝ → ℝ} {k : κ} {color : J → κ}
    {G : J → ℝ → ℝ} {r s : J → ℕ}
    (hB : Regions B ξ)
    (h : ∀ᶠ X : ℝ in atTop, UniformError X (w X) (B X) k color G r s) :
    Tendsto (fun X => ∑ p ∈ pairs (B X k), crossNorm X (w X) color (B X) G p r s)
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (errorVolume_limit hB k color r s)
  · exact Eventually.of_forall fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => siftDefectNorm_nonneg _ _ _ _ _
  filter_upwards [eventually_gt_atTop 1,h] with X hx he using total_error_bound hx he

end PrimeGapChains.ShiftSample
