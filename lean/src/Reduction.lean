import Threshold
import Extraction
import Geometry
import Density

open Finset Filter
open scoped Classical
namespace PrimeGapChains

theorem good_words {k K : ℕ} (ht : BasicThreshold k K) :
    ∃ Λ : Fin K → ℝ, (∀ i, 0 < Λ i) ∧ ∃ η : ℝ, 0 < η ∧
      ∀ B : ℝ, 0 < B → ∃ c : ℝ, 0 < c ∧
      ∀ (S : Finset ℕ) (W : ℕ → ℝ) (w : ℕ → List (Fin K)) (R₀ : ℕ → ℕ),
        (∀ m ∈ S, (w m).Pairwise (· ≤ ·)) →
        MomentBounds S W (fun i m => (w m).count i) R₀ Λ 4 η B →
        c * S.card ≤ ((S.filter (fun m => HasChain k (w m) ∧ R₀ m = 0)).card : ℝ) := by
  have hk : 0 < k := by unfold BasicThreshold at ht; rcases ht with h|h <;> omega
  have hs : (k : ℝ) < ∑ i : Fin K, Extraction.target 4 (wordHeight k i) :=
    basic_threshold_score ht
  obtain ⟨Λ,hΛ,η,hη,h⟩ := finiteExtraction ℕ (wordHeight k) (wordHeight_pos hk)
    (Nat.cast_nonneg k) (by norm_num : (0:ℝ) < 4) hs
  refine ⟨Λ,hΛ,η,hη,fun B hB => ?_⟩
  obtain ⟨c,hc,he⟩ := h B hB
  refine ⟨c,hc,fun S W w R₀ hw hm => he S W _ R₀ (fun m => HasChain k (w m)) hm ?_⟩
  intro m hmem
  rw [← Nat.cast_sum, word_count_sum]
  exact word_score_le hk _ (hw m hmem)

/-- Each pair of starting index and shift determines at most one base integer. -/
theorem distinct_starts {S J : Finset ℕ} {P : ℕ → Prop}
    (h : ∀ m ∈ S, ∃ n, P n ∧ ∃ a ∈ J, m + a = Nat.nth Nat.Prime n) :
    ∃ T : Finset ℕ, S.card ≤ T.card * J.card ∧ ∀ n ∈ T, P n := by
  choose! f hf using h
  choose! a ha using fun m hm => (hf m hm).2
  refine ⟨S.image f, ?_, ?_⟩
  · rw [← card_product]
    apply card_le_card_of_injOn (fun m => (f m,a m))
    · exact fun m hm => mem_product.mpr ⟨mem_image_of_mem _ hm,(ha m hm).1⟩
    · intro m hm l hl he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      have e := (ha m hm).2
      rw [h₁,h₂,(ha l hl).2.symm] at e
      exact Nat.add_right_cancel e
  · intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact (hf m hm).1

theorem density_of_boxes {k K : ℕ} {C A : ℝ} (hk : 0 < k) (hb : DifferenceBoxes k K)
    (hC : 0 < C) (hA : 1 < A) :
    ∃ D : ℝ, C < D ∧ ∀ P ∈ ({RisingChain k C D A, FallingChain k C D A} : Set (ℕ → Prop)),
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, δ * N ≤ (((range N).filter P).card : ℝ) := by
  obtain ⟨hd,hr,hf⟩ := chains_of_differenceBoxes hb hC hA
  refine ⟨_,hd,fun P hp => index_density hk P ?_⟩
  rcases hp with rfl | hp
  · exact hr
  · rw [Set.mem_singleton_iff.mp hp]
    exact hf

end PrimeGapChains
