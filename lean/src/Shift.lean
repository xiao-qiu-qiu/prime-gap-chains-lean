import AnalyticNumberTheory.PrimeDistribution.ArithmeticProgressions

open AnalyticNumberTheory.PrimeDistribution Finset
namespace PrimeGapChains

theorem endpoint_shift {x : ℝ} (hx : 0 ≤ x) (a q b : ℕ) :
    piAP (x + a) q b - piAP x q b ∈ Set.Icc (0 : ℝ) a := by
  refine ⟨sub_nonneg.mpr (piAP_mono (by simp)), ?_⟩
  let S (y : ℝ) := (Icc 1 ⌊y⌋₊).filter fun p => Nat.Prime p ∧ p ≡ b [MOD q]
  have hs : S (x+a) ⊆ S x ∪ Ioc ⌊x⌋₊ ⌊x+a⌋₊ := by
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    obtain ⟨hp₁,hp₂⟩ := mem_Icc.mp hp
    rcases le_or_gt p ⌊x⌋₊ with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp₁,h⟩,hb⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨h,hp₂⟩)
  have he := (card_le_card hs).trans (card_union_le _ _)
  rw [Nat.card_Ioc, Nat.floor_add_natCast hx, Nat.add_sub_cancel_left] at he
  rw [sub_le_iff_le_add,add_comm (a : ℝ) (piAP x q b)]
  change ((S (x+a)).card : ℝ) ≤ (S x).card + (a : ℝ)
  exact_mod_cast he

theorem interval_shift {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a q b : ℕ) :
    |(piAP (y + a) q b - piAP (x + a) q b) - (piAP y q b - piAP x q b)| ≤ a := by
  obtain ⟨h₁,h₂⟩ := endpoint_shift hx a q b
  obtain ⟨h₃,h₄⟩ := endpoint_shift hy a q b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end PrimeGapChains
