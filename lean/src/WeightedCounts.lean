import Counting
import Listing

open Filter Finset
open scoped Classical
namespace PrimeGapChains

variable {K k : ℕ} {β : Fin K → ℝ} {ε : ℝ}

/-- The analytic input. All constants are chosen before the scale X. -/
def WeightedCounts (V : WindowLayout β ε) : Prop :=
  ∀ Λ : Fin K → ℝ, (∀ i, 0 < Λ i) → ∀ η : ℝ, 0 < η →
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      let S := Ioc ⌊X⌋₊ ⌊2 * X⌋₊
      ∃ (W : ℕ → ℝ) (w : ℕ → List (Fin K)) (R₀ : ℕ → ℕ),
        (∀ m ∈ S, V.Listing X m (w m)) ∧
        (∀ m ∈ S, R₀ m = 0 → ∀ q : ℕ, V.Bad X m q → ¬ Nat.Prime q) ∧
        MomentBounds S W (fun i m => (w m).count i) R₀ Λ 4 η B

theorem boxes_of_weightedCounts (ht : BasicThreshold k K) (hε : 0 < ε)
    (V : WindowLayout β ε) (hv : WeightedCounts V) : ManyStarts k (InDifferenceBox k β ε) := by
  obtain ⟨Λ,hΛ,η,hη,h⟩ := good_words ht
  obtain ⟨B,hB,hw⟩ := hv Λ hΛ η hη
  obtain ⟨c,hc,he⟩ := h B hB
  apply boxes_of_detections V hε
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hw, eventually_gt_atTop 2] with X hx hX
  have hx₁ : 1 < X := by linarith
  let S := Ioc ⌊X⌋₊ ⌊2 * X⌋₊
  obtain ⟨W,w,R₀,hl,hbad,hm⟩ := hx
  have hcard : X / 2 ≤ (S.card : ℝ) := by
    have hx₀ : 0 ≤ X := by linarith
    unfold S
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (show X ≤ 2 * X by linarith))]
    linarith [Nat.floor_le hx₀, Nat.lt_floor_add_one (2 * X)]
  have hgood := he S W w R₀ (fun m hmem => (hl m hmem).pairwise hx₁) hm
  refine ⟨_,le_trans ?_ hgood,?_⟩
  · rw [div_mul_eq_mul_div, ← mul_div_assoc']
    exact mul_le_mul_of_nonneg_left hcard hc.le
  intro m hmem
  obtain ⟨hs,hchain,hzero⟩ := mem_filter.mp hmem
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hs
  exact ⟨Nat.floor_lt (by linarith) |>.mp h₁, Nat.le_floor_iff (by linarith) |>.mp h₂,
    (hl m hs).detected hx₁ hchain (hbad m hs hzero)⟩

theorem differenceBoxes_of_weightedCounts (ht : BasicThreshold k K)
    (hw : ∀ (β : Fin K → ℝ), Monotone β → ∀ ε : ℝ, 0 < ε →
      ∀ V : WindowLayout β ε, WeightedCounts V) : DifferenceBoxes k K := by
  intro β hβ ε hε
  obtain ⟨V⟩ := WindowLayout.exists_layout hβ hε
  exact boxes_of_weightedCounts ht hε V (hw β hβ ε hε V)

end PrimeGapChains
