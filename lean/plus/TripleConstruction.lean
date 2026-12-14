import TripleSieve
import SmoothChannel

open Finset
open scoped ContDiff
noncomputable section
namespace PrimeGapChains

set_option maxRecDepth 4000

namespace TripleRect

def left : TripleIndex → ℝ
  | none => 0
  | some i => 0.073 + i.val * (0.087 / 80 : ℝ)

def right : TripleIndex → ℝ
  | none => 0.073
  | some i => 0.073 + (i.val + 1 : ℝ) * (0.087 / 80)

def height (i : TripleIndex) : ℝ := 0.233 - right i

def area (i : TripleIndex) : ℝ := (right i - left i) * height i

theorem bounds (i : TripleIndex) :
    0 ≤ left i ∧ left i < right i ∧ right i ≤ 0.16 ∧ 0 < height i ∧ height i ≤ 0.16 := by
  cases i with
  | none => norm_num [height, right, left]
  | some i =>
    have hi : (i.val : ℝ) ≤ 79 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hi' : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    simp only [height, right, left]
    constructor
    · positivity
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem separated {i j : TripleIndex} (hne : i ≠ j) :
    right i ≤ left j ∨ right j ≤ left i := by
  match i, j with
  | none, none => exact (hne rfl).elim
  | none, some j => exact .inl (le_add_of_nonneg_right (by positivity))
  | some i, none => exact .inr (le_add_of_nonneg_right (by positivity))
  | some i, some j =>
    have h : i.val ≠ j.val := fun he => hne (congrArg some (Fin.ext he))
    rcases lt_or_gt_of_ne h with h|h
    · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
      exact .inl (add_le_add le_rfl (mul_le_mul_of_nonneg_right h' (by norm_num)))
    · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
      exact .inr (add_le_add le_rfl (mul_le_mul_of_nonneg_right h' (by norm_num)))

theorem total_area : ∑ i, area i = 0.02176819375 := by
  have h (i : Fin 80) : area (some i) =
      0.087 / 80 * (0.16 - 0.087 / 80 - (i.val : ℝ) * (0.087 / 80)) := by
    simp only [area, height, right, left]
    ring
  have hs : ∑ i : Fin 80, (i.val : ℝ) = 3160 := by
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
    norm_num
  rw [Fintype.sum_option]
  simp_rw [h]
  rw [← mul_sum, sum_sub_distrib, ← sum_mul, hs, sum_const]
  norm_num [area, height, right, left]

theorem channel {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ G : ℝ → ℝ, HasCompactSupport G ∧ ContDiff ℝ ∞ G ∧ G 0 = 1 ∧
      (∀ t, b ≤ t → G t = 0) ∧
      (∀ t, 0 ≤ t → t ≤ a ∨ b ≤ t → deriv G t = 0) ∧
      0 < energy G ∧ energy G ≤ 1.0001 / (b - a) := by
  have h : 0 < b - a := sub_pos.mpr hab
  obtain ⟨G,hc,hd,h0,hv,hf,he,hu⟩ :=
    exists_smooth_channel ha hab (show 0 < 0.0001 / (b - a) by positivity)
  exact ⟨G,hc,hd,h0,hv,hf,he,hu.le.trans (by rw [← add_div]; norm_num)⟩

private theorem component_bound {x y E D : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hE : E ≤ 1.0001 / x) (hD : D ≤ 1.0001 / y) (hd : 0 < D) :
    (x*y / 0.02176819375)^2 * E * D ≤
      (1.0001 / 0.02176819375)^2 * (x*y) := by
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hE hD hd.le (by positivity))
    (sq_nonneg _)).trans_eq ?_
  field_simp

theorem mass_bound {G F : TripleIndex → ℝ → ℝ}
    (hG : ∀ i, energy (G i) ≤ 1.0001 / (right i - left i))
    (hF : ∀ i, energy (F i) ≤ 1.0001 / (height i - 0))
    (hpos : ∀ i, 0 < energy (F i)) :
    (∑ i, (area i / 0.02176819375)^2 * energy (G i) * energy (F i)) < 46 := by
  have h (i) : (area i / 0.02176819375)^2 * energy (G i) * energy (F i) ≤
      (1.0001 / 0.02176819375)^2 * area i := by
    exact component_bound (sub_pos.mpr (bounds i).2.1) (bounds i).2.2.2.1
      (hG i) (by simpa only [sub_zero] using hF i) (hpos i)
  apply (sum_le_sum (s := univ) fun i _ => h i).trans_lt
  rw [← mul_sum, total_area]
  norm_num

end TripleRect
open TripleRect

theorem exists_tripleSieve : Nonempty TripleSieve := by
  choose G hGc hGs hG0 hGv hGd _ hGe using fun i =>
    TripleRect.channel (bounds i).1 (bounds i).2.1
  choose F hFc hFs hF0 hFv hFd hFp hFe using fun i =>
    TripleRect.channel le_rfl (bounds i).2.2.2.1
  refine ⟨⟨G,F,right,height,fun i => area i / 0.02176819375,hG0,hF0,hGv,hFv,
    fun i => (bounds i).2.2.1, fun i => (bounds i).2.2.2.2,
    fun i => (bounds i).1.trans_lt (bounds i).2.1, fun i => (bounds i).2.2.2.1,
    ?_,?_,?_,hGs,hFs,hGc,hFc,?_,?_,?_, mass_bound hGe hFe hFp⟩⟩
  · intro i
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (bounds i).2.1.le)
      (bounds i).2.2.2.1.le) (by norm_num)
  · intro i
    unfold height
    linarith
  · rw [← sum_div,total_area]
    norm_num
  · exact fun i => hGd i 0 le_rfl (.inl (bounds i).1)
  · exact fun i => hFd i 0 le_rfl (.inl le_rfl)
  · intro i j hij t ht
    rcases separated hij with h|h
    · rcases le_total t (left j) with hj|hj
      · rw [hGd j t ht.le (.inl hj),mul_zero]
      · rw [hGd i t ht.le (.inr (h.trans hj)),zero_mul]
    · rcases le_total t (left i) with hi|hi
      · rw [hGd i t ht.le (.inl hi),zero_mul]
      · rw [hGd j t ht.le (.inr (h.trans hi)),mul_zero]

end PrimeGapChains
