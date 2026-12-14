import Word
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.BigOperators
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.FieldSimp

/-! The numerical criterion for the basic factorial-moment constant `κ = 4`. -/

namespace PrimeGapChains

open Finset

variable {k K : ℕ}

/-- Node counts for the basic version of the finite-difference theorem. -/
def BasicThreshold (k K : ℕ) : Prop :=
  (k = 1 ∧ 5 ≤ K) ∨
  (2 ≤ k ∧ 8 * (k : ℝ) ^ 2 - 2 * k * (harmonic (k - 1) : ℝ) - 2 < K)

private theorem harmonic_le_nat (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  rw [harmonic, Rat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ range n, (1 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [Rat.cast_inv, Rat.cast_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos i)
    _ = _ := by simp

theorem BasicThreshold.two_mul_le (h : BasicThreshold k K) : 2 * k ≤ K := by
  rcases h with ⟨rfl, hK⟩ | ⟨hk, hK⟩
  · omega
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hh : (harmonic (k - 1) : ℝ) ≤ k :=
    (harmonic_le_nat _).trans (by exact_mod_cast Nat.sub_le k 1)
  suffices 2 * (k : ℝ) ≤ K by exact_mod_cast this
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/- In units of `1/(8k)`, a window contributes one plus a correction from each end.
The first window at either end has an additional occupancy contribution `k`. -/
private noncomputable def correction (k j : ℕ) : ℝ :=
  if j < k - 1 then (k : ℝ) * (↑(j + 1) : ℝ)⁻¹ + (if j = 0 then (k : ℝ) else 0) - 1
  else 0

private theorem sum_correction (hk : 2 ≤ k) (hK : 2 * k ≤ K) :
    (∑ i : Fin K, correction k i.val) = (k : ℝ) * harmonic (k - 1) + 1 := by
  rw [Fin.sum_univ_eq_sum_range (correction k)]
  have htrunc : ∑ j ∈ range (k - 1), correction k j = ∑ j ∈ range K, correction k j := by
    refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
    simp [correction, show ¬j < k - 1 from mt mem_range.mpr hj]
  rw [← htrunc]
  have hx (j : ℕ) (hj : j ∈ range (k - 1)) : correction k j =
      (k : ℝ) * (↑(j + 1) : ℝ)⁻¹ + (if j = 0 then (k : ℝ) else 0) - 1 :=
    ite_eq_left (mem_range.mp hj)
  rw [sum_congr rfl hx, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq',
    ite_eq_left (mem_range.mpr (by omega)), sum_const, card_range, nsmul_eq_mul]
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  ring

private theorem edge_value (k j : ℕ) (hj : j < k - 1) :
    8 * (k : ℝ) * (if j + 1 = 1 then (1 : ℝ) / 4 else 1 / (2 * 4 * (↑(j + 1) : ℝ))) =
      1 + correction k j := by
  rw [correction, ite_eq_left hj]
  by_cases h : j = 0
  · subst j
    norm_num
    ring
  · rw [ite_eq_right (by omega : ¬ j + 1 = 1), ite_eq_right h, div_eq_mul_inv, mul_inv_rev]
    ring

private theorem scaled_window (hk : 2 ≤ k) (hK : 2 * k ≤ K) (i : Fin K) :
    8 * (k : ℝ) * (if wordHeight k i = 1 then (1 : ℝ) / 4
      else 1 / (2 * 4 * (wordHeight k i : ℝ))) =
      1 + correction k i.val + correction k i.rev.val := by
  have hr := Fin.val_rev i
  by_cases hl : i.val < k - 1
  · have hh : wordHeight k i = i.val + 1 := by unfold wordHeight; omega
    have hzero : correction k i.rev.val = 0 := ite_eq_right (by omega)
    rw [hh, hzero, add_zero, edge_value k _ hl]
  by_cases hr' : i.rev.val < k - 1
  · have hh : wordHeight k i = i.rev.val + 1 := by unfold wordHeight; omega
    have hzero : correction k i.val = 0 := ite_eq_right hl
    rw [hh, hzero, add_zero, edge_value k _ hr']
  have hh : wordHeight k i = k := by unfold wordHeight; omega
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [hh, ite_eq_right (by omega : k ≠ 1), correction, ite_eq_right hl,
    correction, ite_eq_right hr']
  field_simp
  ring

/-- Exact sum of the basic target scores, scaled by `8k`. -/
theorem basic_score_sum (hk : 2 ≤ k) (hK : 2 * k ≤ K) :
    8 * (k : ℝ) * (∑ i : Fin K, if wordHeight k i = 1 then (1 : ℝ) / 4
      else 1 / (2 * 4 * (wordHeight k i : ℝ))) =
      (K : ℝ) + 2 * k * (harmonic (k - 1) : ℝ) + 2 := by
  have hrev : (∑ i : Fin K, correction k i.rev.val) = ∑ i : Fin K, correction k i.val :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin K => correction k i.val)
  rw [mul_sum]
  simp_rw [scaled_window hk hK]
  rw [sum_add_distrib, sum_add_distrib, hrev, sum_correction hk hK]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem basic_threshold_score (h : BasicThreshold k K) :
    (k : ℝ) < ∑ i : Fin K, if wordHeight k i = 1 then (1 : ℝ) / 4
      else 1 / (2 * 4 * (wordHeight k i : ℝ)) := by
  have hsize := h.two_mul_le
  rcases h with ⟨rfl, hK⟩ | ⟨hk, hK⟩
  · have h1 (i : Fin K) : wordHeight 1 i = 1 := by unfold wordHeight; omega
    simp only [h1, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one]
    linarith [show (5 : ℝ) ≤ K by exact_mod_cast hK]
  · have hpos : 0 < 8 * (k : ℝ) := by exact_mod_cast (by omega : 0 < 8 * k)
    apply (mul_lt_mul_iff_right₀ hpos).mp
    rw [basic_score_sum hk hsize]
    linarith

end PrimeGapChains
