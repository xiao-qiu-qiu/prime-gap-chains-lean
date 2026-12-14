import Channel
import SmoothChannel

/-! Disjoint dyadic derivative supports with a uniform budget for all degree offsets. -/

open Filter Finset
open scoped ContDiff

namespace PrimeGapChains

private theorem channel_on_half {b : ℝ} (hb : 0 < b) :
    ∃ F : ℝ → ℝ, HasCompactSupport F ∧ ContDiff ℝ ∞ F ∧ F 0 = 1 ∧
      (∀ t, b ≤ t → F t = 0) ∧
      (∀ t, 0 ≤ t → t ≤ b / 2 ∨ b ≤ t → deriv F t = 0) ∧
      0 < energy F ∧ energy F * b ≤ 3 := by
  obtain ⟨F, hc, hs, h0, hv, hd, he, hu⟩ :=
    exists_smooth_channel (half_pos hb).le (half_lt_self hb) (one_div_pos.mpr hb)
  refine ⟨F, hc, hs, h0, hv, hd, he, ?_⟩
  refine (mul_le_mul_of_nonneg_right hu.le hb.le).trans_eq ?_
  rw [show b - b / 2 = b / 2 by ring]
  field_simp
  ring

private theorem dyadic_separation {B : ℝ} (hB : 0 < B) {N : ℕ} {i j : Fin N} (hij : i < j) :
    B / 2 ^ j.val ≤ (B / 2 ^ i.val) / 2 := by
  rw [show B / 2 ^ i.val / 2 = B / 2 ^ (i.val + 1) by rw [pow_succ]; ring]
  apply div_le_div_of_nonneg_left hB.le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (show i.val + 1 ≤ j.val from hij)

/-- Choose the number of channels first. Shrinking their outer radii afterwards absorbs
both the arbitrary degree offset and the rounding loss. -/
theorem eventually_channel_budget {ξ τ : ℝ} (hξ : 0 < ξ) (a : ℝ) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, ∃ G b d, ChannelBudget (N := N) ξ a τ M G b d := by
  have hlim : Tendsto (fun N : ℕ => 6 * ξ * a ^ 2 / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds (half_pos hτ))]
    with N hN hsmall
  intro M
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let B : ℝ := τ / (2 * N * (M + 3 : ℝ))
  have hB : 0 < B := by unfold B; positivity
  let b (i : Fin N) := B / 2 ^ i.val
  have hb (i) : 0 < b i := by unfold b; positivity
  have hb' (i) : b i ≤ B := div_le_self hB.le (one_le_pow₀ (by norm_num))
  choose G hc hs h0 hv hd he hu using fun i => channel_on_half (hb i)
  let r (i : Fin N) := 2 * (ξ * (a / N) ^ 2 * energy (G i)) + M + 2
  let d (i : Fin N) := ⌈r i⌉₊
  refine ⟨G, b, d, hc, hs, h0, hb, hv, fun i => hd i 0 le_rfl (.inl (half_pos (hb i)).le),
    ?_, he, fun i => Nat.le_ceil (r i), ?_⟩
  · intro i j hij t ht
    have hsep {i j : Fin N} (hij : i < j) : deriv (G i) t * deriv (G j) t = 0 := by
      rcases le_total (b j) t with h | h
      · rw [hd j t ht.le (.inr h), mul_zero]
      · rw [hd i t ht.le (.inl (h.trans (dyadic_separation hB hij))), zero_mul]
    rcases lt_or_gt_of_ne hij with h | h
    · exact hsep h
    · rw [mul_comm]; exact hsep h
  · have hcost (i : Fin N) : (d i : ℝ) * b i ≤ 6 * ξ * (a / N) ^ 2 + (M + 3 : ℝ) * B := by
      have hr : 0 ≤ r i := by
        have := he i
        unfold r
        positivity
      refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hr).le (hb i).le).trans ?_
      unfold r
      have hmain := mul_le_mul_of_nonneg_left (hu i) (show 0 ≤ 2 * ξ * (a / N) ^ 2 by positivity)
      have hoff := mul_le_mul_of_nonneg_left (hb' i) (show 0 ≤ (M + 3 : ℝ) by positivity)
      linarith only [hmain, hoff]
    refine (sum_le_sum (s := univ) fun i _ => hcost i).trans_lt ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    have hmain : (N : ℝ) * (6 * ξ * (a / N) ^ 2) = 6 * ξ * a ^ 2 / N := by
      field_simp
    have hoff : (N : ℝ) * ((M + 3 : ℝ) * B) = τ / 2 := by
      unfold B
      field_simp
    rw [hmain, hoff]
    linarith

end PrimeGapChains
