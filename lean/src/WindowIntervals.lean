import Windows
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max

/-! Integer windows, their complement, and the limiting volumes in units of `log X`. -/

open Finset Filter Real
open scoped Topology
noncomputable section
namespace PrimeGapChains.WindowLayout

variable {K : ℕ} {β : Fin K → ℝ} {ε X : ℝ}

/-- A component of the complement starts at zero or at a right endpoint. -/
private theorem gaps (N : ℕ) (a b : Fin K → ℕ) :
    ∃ (J : Finset ℕ) (s t : ℕ → ℕ),
      range N \ univ.biUnion (fun i => Ico (a i) (b i)) = J.biUnion (fun j => Ico (s j) (t j)) ∧
      J.card ≤ K + 1 := by
  let T := range N \ univ.biUnion (fun i => Ico (a i) (b i))
  let J := insert 0 (univ.image b)
  have miss (j : ℕ) : ∃ t, j ≤ t ∧ t ∉ T := by
    refine ⟨j + N, by omega, fun h => ?_⟩
    have := mem_range.mp (mem_sdiff.mp h).1
    omega
  let t (j : ℕ) := Nat.find (miss j)
  refine ⟨J, id, t, ?_, ?_⟩
  · ext x
    rw [mem_biUnion]
    constructor
    · intro hx
      let U := J.filter (· ≤ x)
      have hn : U.Nonempty := ⟨0, mem_filter.mpr ⟨mem_insert_self .., Nat.zero_le _⟩⟩
      let j := U.max' hn
      obtain ⟨hj, hjx⟩ := mem_filter.mp (U.max'_mem hn)
      refine ⟨j, hj, mem_Ico.mpr ⟨hjx, ?_⟩⟩
      by_contra! ht
      obtain ⟨hjt, hmiss⟩ := Nat.find_spec (miss j)
      apply hmiss
      obtain ⟨hxN, hx'⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨mem_range.mpr (ht.trans_lt (mem_range.mp hxN)), ?_⟩
      intro hm
      obtain ⟨i, hi, hti⟩ := mem_biUnion.mp hm
      obtain ⟨ha, hb⟩ := mem_Ico.mp hti
      have hbx : b i ≤ x := le_of_not_gt fun h =>
        hx' (mem_biUnion.mpr ⟨i, hi, mem_Ico.mpr ⟨ha.trans ht, h⟩⟩)
      have hbj : b i ≤ j := U.le_max' _ (mem_filter.mpr
        ⟨mem_insert_of_mem (mem_image_of_mem b hi), hbx⟩)
      exact hb.not_ge (hbj.trans hjt)
    · rintro ⟨j, _, h⟩
      obtain ⟨hj, hx⟩ := mem_Ico.mp h
      exact of_not_not (fun hmiss => (Nat.find_min (miss j) hx ⟨hj, hmiss⟩))
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans_eq (by simp)) 1)

variable (V : WindowLayout β ε)

def shifts (X : ℝ) (i : Fin K) : Finset ℕ :=
  Ico ⌈V.left i * log X⌉₊ ⌈(V.left i + V.width) * log X⌉₊

def covered (X : ℝ) : Finset ℕ := univ.biUnion (V.shifts X)

def block (X : ℝ) : Option (Fin K) → Finset ℕ
  | some i => V.shifts X i
  | none => range ⌈(V.H + 1) * log X⌉₊ \ V.covered X

def lengths : Option (Fin K) → ℝ
  | some _ => V.width
  | none => V.H + 1 - K * V.width

theorem mem_shifts {x : ℕ} {i : Fin K} :
    x ∈ V.shifts X i ↔ V.left i * log X ≤ x ∧ (x : ℝ) < (V.left i + V.width) * log X := by
  rw [shifts, mem_Ico, Nat.ceil_le, Nat.lt_ceil]

theorem mem_covered {x : ℕ} : x ∈ V.covered X ↔ ∃ i, x ∈ V.shifts X i := by
  simp [covered]

theorem shifts_disjoint (hX : 1 < X) : Pairwise (fun i j => Disjoint (V.shifts X i) (V.shifts X j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨hil, hiu⟩ := V.mem_shifts.mp hi
  obtain ⟨hjl, hju⟩ := V.mem_shifts.mp hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hiu.not_ge ((mul_lt_mul_of_pos_right (V.separated i j h) (log_pos hX)).le.trans hjl)
  · exact hju.not_ge ((mul_lt_mul_of_pos_right (V.separated j i h) (log_pos hX)).le.trans hil)

theorem covered_subset (hX : 1 < X) : V.covered X ⊆ range ⌈V.H * log X⌉₊ := by
  intro x hx
  obtain ⟨i, hi⟩ := V.mem_covered.mp hx
  rw [mem_range, Nat.lt_ceil]
  exact (V.mem_shifts.mp hi).2.trans_le (mul_le_mul_of_nonneg_right (V.bounded i) (log_pos hX).le)

theorem shifts_size (i : Fin K) :
    Tendsto (fun X => ((V.shifts X i).card : ℝ) / log X) atTop (𝓝 V.width) := by
  have hl := V.left_nonneg i
  have hw := V.width_pos
  have hh := (tendsto_nat_ceil_mul_div_atTop (add_nonneg hl hw.le)).sub
    (tendsto_nat_ceil_mul_div_atTop hl)
  rw [add_sub_cancel_left] at hh
  apply (hh.comp tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop 1] with X hX
  simp only [Function.comp_apply, shifts, Nat.card_Ico]
  rw [Nat.cast_sub (Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hw.le) (log_pos hX).le)), sub_div]

theorem covered_size :
    Tendsto (fun X => ((V.covered X).card : ℝ) / log X) atTop (𝓝 (K * V.width)) := by
  have h := tendsto_finsetSum univ (fun i _ => V.shifts_size i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with X hX
  rw [covered, card_biUnion (fun _ _ _ _ hij => V.shifts_disjoint hX hij), Nat.cast_sum]
  simp only [div_eq_mul_inv, sum_mul]

theorem lengths_pos (i : Option (Fin K)) : 0 < V.lengths i := by
  cases i with
  | some i => exact V.width_pos
  | none =>
    have hH := (tendsto_nat_ceil_mul_div_atTop V.H_pos.le).comp tendsto_log_atTop
    have h : K * V.width ≤ V.H := by
      apply le_of_tendsto_of_tendsto V.covered_size hH
      filter_upwards [eventually_gt_atTop 1] with X hX
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((card_le_card
        (V.covered_subset hX)).trans_eq (card_range _))) (log_pos hX).le
    rw [lengths]
    linarith

theorem block_size (i : Option (Fin K)) :
    Tendsto (fun X => ((V.block X i).card : ℝ) / log X) atTop (𝓝 (V.lengths i)) := by
  cases i with
  | some i => exact V.shifts_size i
  | none =>
    have hH := (tendsto_nat_ceil_mul_div_atTop (add_nonneg V.H_pos.le zero_le_one)).comp
      tendsto_log_atTop
    apply (hH.sub V.covered_size).congr'
    filter_upwards [eventually_gt_atTop 1] with X hX
    have hs := (V.covered_subset hX).trans (range_mono (Nat.ceil_mono
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (log_pos hX).le)))
    rw [block, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs), card_range, sub_div]
    rfl

theorem block_intervals (X : ℝ) (i : Option (Fin K)) :
    ∃ (J : Finset ℕ) (a b : ℕ → ℕ), V.block X i = J.biUnion (fun j => Ico (a j) (b j)) ∧
      J.card ≤ K + 1 := by
  cases i with
  | some i =>
    refine ⟨{0}, fun _ => ⌈V.left i * log X⌉₊, fun _ => ⌈(V.left i + V.width) * log X⌉₊, ?_, ?_⟩
    · simp [block, shifts]
    · simp
  | none =>
    exact gaps ⌈(V.H + 1) * log X⌉₊ (fun i => ⌈V.left i * log X⌉₊)
      (fun i => ⌈(V.left i + V.width) * log X⌉₊)

end PrimeGapChains.WindowLayout
end
