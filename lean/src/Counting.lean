import Reduction
import Windows

open Finset Filter Real
open scoped Classical
namespace PrimeGapChains

variable {k K : ℕ} {β : Fin K → ℝ} {ε : ℝ}

theorem boxes_of_detections (W : WindowLayout β ε) (hε : 0 < ε)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∃ S : Finset ℕ,
      c * X ≤ S.card ∧ ∀ m ∈ S, X < (m : ℝ) ∧ (m : ℝ) ≤ 2 * X ∧ W.Detected k X m) :
    ManyStarts k (InDifferenceBox k β ε) := by
  obtain ⟨c,hc,h⟩ := h
  have hH := W.H_pos
  have hD : 0 < W.H + 1 := by positivity
  refine ⟨c / (2 * (W.H + 1)), by positivity, ?_⟩
  filter_upwards [h,W.eventually_box hε k, eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    isLittleO_log_id_atTop.bound (by positivity : 0 < c / (2 * (W.H + 1)))] with X hs hb hx hl ho
  have hx' : 0 < X := by linarith
  have hl' : 0 < log X := by linarith
  simp only [id_eq, Real.norm_eq_abs, abs_of_pos hl', abs_of_pos hx'] at ho
  let J := range (⌊W.H * log X⌋₊ + 1)
  have hj : (J.card : ℝ) ≤ (W.H + 1) * log X := by
    simp only [J, card_range, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ W.H * log X by positivity)]
  obtain ⟨S,hS,hm⟩ := hs
  let U := S.filter fun m : ℕ => (m : ℝ) + W.H * log X ≤ 2 * X
  have hu : S.card ≤ U.card + J.card := by
    have ht : (S \ U).card ≤ J.card := by
      apply card_le_card_of_injOn (fun m => ⌊2 * X⌋₊ - m)
      · intro m hmem
        obtain ⟨hms,hmu⟩ := mem_sdiff.mp hmem
        have hleft : 2 * X < m + W.H * log X := lt_of_not_ge fun e => hmu (mem_filter.mpr ⟨hms,e⟩)
        apply mem_range.mpr
        apply Nat.lt_succ_of_le
        apply Nat.le_floor
        rw [Nat.cast_sub (Nat.le_floor (hm m hms).2.1)]
        linarith [Nat.floor_le (show 0 ≤ 2 * X by positivity)]
      · intro m hm' n hn' he
        have hm₁ := Nat.le_floor (hm m (mem_sdiff.mp hm').1).2.1
        have hn₁ := Nat.le_floor (hm n (mem_sdiff.mp hn').1).2.1
        dsimp only at he
        omega
    rw [card_sdiff_of_subset (filter_subset _ _)] at ht
    change S.card - U.card ≤ J.card at ht
    omega
  have hu' : c * X / 2 ≤ (U.card : ℝ) := by
    have huℝ : (S.card : ℝ) ≤ U.card + (J.card : ℝ) := by exact_mod_cast hu
    rw [div_mul_eq_mul_div] at ho
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * (W.H + 1))).mp ho]
  have hw : ∀ m ∈ U, ∃ n, (InDyadic k X n ∧ InDifferenceBox k β ε n) ∧
      ∃ a ∈ J, m + a = Nat.nth Nat.Prime n := by
    intro m hmu
    obtain ⟨hms,hend⟩ := mem_filter.mp hmu
    obtain ⟨hstart,_,hd⟩ := hm m hms
    obtain ⟨n,hn,hbox,hlo,hhi⟩ := hb m hstart hend hd
    have hmn : m ≤ Nat.nth Nat.Prime n := by unfold primeAt at hlo; exact_mod_cast hlo
    refine ⟨n,⟨hn,hbox⟩,_,?_,Nat.add_sub_of_le hmn⟩
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    rw [Nat.cast_sub hmn]
    unfold primeAt at hhi
    linarith
  obtain ⟨T,hT,hp⟩ := distinct_starts hw
  refine ⟨T,?_,hp⟩
  have ht : (U.card : ℝ) ≤ (T.card : ℝ) * J.card := by exact_mod_cast hT
  rw [div_le_iff₀ hl', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) T.card)]

end PrimeGapChains
