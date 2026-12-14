import TripleBand

open Filter Finset Real
noncomputable section
namespace PrimeGapChains

private def reciprocalSum (A : Finset ℕ) (n : ℕ) :=
  ∑ S ∈ A.powersetCard n, ((∏ p ∈ S, p : ℕ) : ℝ)⁻¹

private theorem reciprocalSum_insert {A : Finset ℕ} {x : ℕ} (hx : x ∉ A) (n : ℕ) :
    reciprocalSum (insert x A) (n+1) =
      reciprocalSum A (n+1) + (x : ℝ)⁻¹ * reciprocalSum A n := by
  have hout (S : Finset ℕ) (hs : S ∈ A.powersetCard n) : x ∉ S :=
    fun h => hx ((mem_powersetCard.mp hs).1 h)
  have hd : Disjoint (A.powersetCard (n+1)) ((A.powersetCard n).image (insert x)) := by
    rw [disjoint_left]
    intro S hs h
    obtain ⟨t, _, rfl⟩ := mem_image.mp h
    exact hx ((mem_powersetCard.mp hs).1 (mem_insert_self _ _))
  have hinj : Set.InjOn (fun s : Finset ℕ => insert x s) ↑(A.powersetCard n) := by
    intro s hs t ht he
    simpa only [erase_insert (hout s hs),erase_insert (hout t ht)] using
      congrArg (fun y : Finset ℕ => y.erase x) he
  rw [reciprocalSum, powersetCard_succ_insert hx, sum_union hd, sum_image hinj]
  congr 1
  rw [reciprocalSum,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [prod_insert (hout S hS), Nat.cast_mul, mul_inv]

private theorem triple_sum_le (A : Finset ℕ) :
    reciprocalSum A 1 = (∑ p ∈ A, (p : ℝ)⁻¹) ∧
    2 * reciprocalSum A 2 ≤ (∑ p ∈ A, (p : ℝ)⁻¹)^2 ∧
    6 * reciprocalSum A 3 ≤ (∑ p ∈ A, (p : ℝ)⁻¹)^3 := by
  induction A using Finset.induction_on with
  | empty =>
    have h (n : ℕ) : (∅ : Finset ℕ).powersetCard (n+1) = ∅ :=
      not_nonempty_iff_eq_empty.mp (by simp)
    norm_num [reciprocalSum, h]
  | @insert x A hx ih =>
    rw [reciprocalSum_insert hx 0, reciprocalSum_insert hx 1, reciprocalSum_insert hx 2,
      sum_insert hx, ih.1]
    have h0 : reciprocalSum A 0 = 1 := by simp [reciprocalSum]
    have hx0 : 0 ≤ (x : ℝ)⁻¹ := by positivity
    have ha : 0 ≤ ∑ p ∈ A, (p : ℝ)⁻¹ := by positivity
    refine ⟨by rw [h0,mul_one,add_comm],?_,?_⟩
    · nlinarith [ih.2.1, sq_nonneg (x : ℝ)⁻¹]
    · linarith [ih.2.2, mul_le_mul_of_nonneg_left ih.2.1 hx0, pow_nonneg hx0 3,
        mul_nonneg (sq_nonneg (x : ℝ)⁻¹) ha]

theorem eventually_tripleDensity_le :
    ∀ᶠ X : ℝ in atTop, tripleDensity X ≤ 0.096 ^ 3 / 6 := by
  filter_upwards [chen_band_recip_lt] with X h
  have ht := (triple_sum_le (chenBand X)).2.2.trans (pow_le_pow_left₀ (by positivity) h.le 3)
  change reciprocalSum (chenBand X) 3 ≤ _
  linarith

theorem card_triples_le {X : ℝ} (hx : 1 < X) :
    ((triples X).card : ℝ) ≤ X ^ (0.532257 : ℝ) := by
  have hx0 := zero_lt_one.trans hx
  have hb : ((chenBand X).card : ℝ) ≤ X ^ (0.177419 : ℝ) := by
    have h := card_filter_le (Icc 1 ⌊X ^ (0.177419 : ℝ)⌋₊) (fun p : ℕ =>
      p.Prime ∧ X ^ (0.16129 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < X ^ (0.177419 : ℝ))
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  rw [triples, card_powersetCard]
  have hc := Nat.choose_le_pow (chenBand X).card 3
  apply (Nat.cast_le (α := ℝ) |>.mpr hc).trans
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 3).trans_eq ?_
  rw [← rpow_mul_natCast hx0.le]
  norm_num

end PrimeGapChains
