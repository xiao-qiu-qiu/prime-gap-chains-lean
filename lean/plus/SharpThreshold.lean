import WeightedCounts

open Finset Filter Real
open scoped Classical
namespace PrimeGapChains

variable {k K : ℕ}

def SharpThreshold (k K : ℕ) : Prop :=
  (k = 1 ∧ 4 ≤ K) ∨
  (2 ≤ k ∧ 7.998 * (k : ℝ) ^ 2 - 2 * k * (harmonic (k - 1) : ℝ) - 2 < K)

theorem SharpThreshold.one (h : 4 ≤ K) : SharpThreshold 1 K := .inl ⟨rfl, h⟩

theorem SharpThreshold.two (h : 26 ≤ K) : SharpThreshold 2 K := by
  refine .inr ⟨le_rfl, lt_of_lt_of_le ?_ (Nat.cast_le.mpr h)⟩
  norm_num [harmonic]

theorem SharpThreshold.pos (h : SharpThreshold k K) : 0 < k := by
  rcases h with ⟨rfl, _⟩ | ⟨hk, _⟩ <;> omega

theorem SharpThreshold.two_mul_le (h : SharpThreshold k K) : 2 * k ≤ K := by
  rcases h with ⟨rfl, hK⟩ | ⟨hk, hK⟩
  · omega
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hh : (harmonic (k - 1) : ℝ) ≤ k := by
    rw [harmonic, Rat.cast_sum]
    calc
      _ ≤ ∑ _i ∈ range (k - 1), (1 : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        rw [Rat.cast_inv, Rat.cast_natCast]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos i)
      _ = ((k - 1 : ℕ) : ℝ) := by simp
      _ ≤ k := Nat.cast_le.mpr (Nat.sub_le _ _)
  suffices 2 * (k : ℝ) ≤ K by exact_mod_cast this
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem sharp_threshold_score (h : SharpThreshold k K) :
    (k : ℝ) < ∑ i : Fin K, Extraction.target 3.999 (wordHeight k i) := by
  have hsize := h.two_mul_le
  rcases h with ⟨rfl, hK⟩ | ⟨hk, hK⟩
  · have h1 (i : Fin K) : wordHeight 1 i = 1 := by unfold wordHeight; omega
    simp only [Extraction.target, h1, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_one]
    norm_num
    linarith [show (4 : ℝ) ≤ K by exact_mod_cast hK]
  · have hscale (i : Fin K) :
        3.999 * Extraction.target 3.999 (wordHeight k i) =
          4 * Extraction.target 4 (wordHeight k i) := by
      unfold Extraction.target
      split <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> norm_num
      ring
    have he : 2 * (k : ℝ) * 3.999 * (∑ i : Fin K, Extraction.target 3.999 (wordHeight k i)) =
        (K : ℝ) + 2 * k * (harmonic (k - 1) : ℝ) + 2 := by
      rw [mul_assoc, mul_sum, sum_congr rfl (fun i _ => hscale i), ← mul_sum, ← mul_assoc,
        show (2 : ℝ) * k * 4 = 8 * k by ring]
      exact basic_score_sum hk hsize
    have hpos : 0 < (2 : ℝ) * k * 3.999 := by
      have : 0 < k := by omega
      positivity
    apply (mul_lt_mul_iff_right₀ hpos).mp
    rw [he]
    linarith

/-- The strengthened moment input for a fixed layout of windows. -/
def SharpWeightedCounts {β : Fin K → ℝ} {ε : ℝ} (V : WindowLayout β ε) : Prop :=
  ∀ Λ : Fin K → ℝ, (∀ i, 0 < Λ i) → ∀ η : ℝ, 0 < η →
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      let S := Ioc ⌊X⌋₊ ⌊2 * X⌋₊
      ∃ (W : ℕ → ℝ) (w : ℕ → List (Fin K)) (R₀ : ℕ → ℕ),
        (∀ m ∈ S, V.Listing X m (w m)) ∧
        (∀ m ∈ S, R₀ m = 0 → ∀ q : ℕ, V.Bad X m q → ¬ Nat.Prime q) ∧
        MomentBounds S W (fun i m => (w m).count i) R₀ Λ 3.999 η B

theorem sharp_boxes_of_layout {β : Fin K → ℝ} {ε : ℝ}
    (ht : SharpThreshold k K) (hε : 0 < ε) (V : WindowLayout β ε)
    (hv : SharpWeightedCounts V) : ManyStarts k (InDifferenceBox k β ε) := by
  obtain ⟨Λ,hΛ,η,hη,h⟩ := finiteExtraction ℕ (wordHeight k) (wordHeight_pos ht.pos)
    (Nat.cast_nonneg k) (by norm_num : (0 : ℝ) < 3.999) (sharp_threshold_score ht)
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
  have hgood := he S W _ R₀ (fun m => HasChain k (w m)) hm (by
    intro m hmem
    rw [← Nat.cast_sum, word_count_sum]
    exact word_score_le ht.pos _ ((hl m hmem).pairwise hx₁))
  refine ⟨_,le_trans ?_ hgood,?_⟩
  · rw [div_mul_eq_mul_div, ← mul_div_assoc']
    exact mul_le_mul_of_nonneg_left hcard hc.le
  intro m hmem
  obtain ⟨hs,hchain,hzero⟩ := mem_filter.mp hmem
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hs
  exact ⟨Nat.floor_lt (by linarith) |>.mp h₁, Nat.le_floor_iff (by linarith) |>.mp h₂,
    (hl m hs).detected hx₁ hchain (hbad m hs hzero)⟩

theorem sharp_difference_boxes_of_weightedCounts
    (hw : ∀ (β : Fin K → ℝ), Monotone β → ∀ ε : ℝ, 0 < ε →
      ∀ V : WindowLayout β ε, SharpWeightedCounts V)
    (ht : SharpThreshold k K) (β : Fin K → ℝ) (hβ : Monotone β) (ε : ℝ) (hε : 0 < ε) :
    let p := fun n => (Nat.nth Nat.Prime n : ℝ)
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∃ s : Finset ℕ,
      c * X / log X ≤ s.card ∧ ∀ n ∈ s, (X < p n ∧ p (n+k) ≤ 2 * X) ∧
        ∃ f : Fin (k+1) → Fin K, StrictMono f ∧ ∀ j : ℕ, ∀ hj : j < k,
          |(p (n+j+1) - p (n+j)) / log (p (n+j)) -
            (β (f ⟨j+1, by omega⟩) - β (f ⟨j, by omega⟩))| < ε := by
  obtain ⟨V⟩ := WindowLayout.exists_layout hβ hε
  exact sharp_boxes_of_layout ht hε V (hw β hβ ε hε V)

theorem sharp_index_density_of_weightedCounts
    (hw : ∀ (β : Fin K → ℝ), Monotone β → ∀ ε : ℝ, 0 < ε →
      ∀ V : WindowLayout β ε, SharpWeightedCounts V)
    (ht : SharpThreshold k K) (β : Fin K → ℝ) (hβ : Monotone β) (ε : ℝ) (hε : 0 < ε) :
    let p := fun n => (Nat.nth Nat.Prime n : ℝ)
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      δ * N ≤ (#{n ∈ range N | ∃ f : Fin (k+1) → Fin K, StrictMono f ∧
        ∀ j : ℕ, ∀ hj : j < k, |(p (n+j+1) - p (n+j)) / log (p (n+j)) -
          (β (f ⟨j+1, by omega⟩) - β (f ⟨j, by omega⟩))| < ε} : ℝ) := by
  apply index_density ht.pos
  exact sharp_difference_boxes_of_weightedCounts hw ht β hβ ε hε

end PrimeGapChains
