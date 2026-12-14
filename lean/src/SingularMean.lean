import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith

/-! Exact average of the truncated singular series over a full CRT residue space. -/

open Finset

noncomputable section

namespace PrimeGapChains

variable {p s : ℕ}

/-- Count occupied classes once, but retain the full tuple length in the denominator. -/
def singularFactor (a : Fin s → Fin p) : ℝ :=
  (1 - ((univ.image a).card : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ s

private theorem vacant_residues (a : Fin s → Fin p) :
    (p : ℝ) - (univ.image a).card =
      ∑ r : Fin p, ∏ i : Fin s, (1 - if a i = r then (1 : ℝ) else 0) := by
  have hsum : ∑ r : Fin p, (if r ∈ univ.image a then (1 : ℝ) else 0) =
      ((univ.image a).card : ℝ) := by
    rw [sum_boole, show univ.filter (· ∈ univ.image a) = univ.image a by ext; simp]
  calc
    _ = ∑ r : Fin p, (1 - if r ∈ univ.image a then (1 : ℝ) else 0) := by
      rw [sum_sub_distrib, hsum]
      simp
    _ = _ := by
      refine sum_congr rfl ?_
      intro r _
      by_cases h : r ∈ univ.image a
      · rw [ite_eq_left h, sub_self]
        obtain ⟨i, hi, hir⟩ := mem_image.mp h
        exact (prod_eq_zero hi (by simp [hir])).symm
      · rw [ite_eq_right h, sub_zero]
        symm
        apply prod_eq_one
        intro i hi
        rw [ite_eq_right (fun hir => h (mem_image.mpr ⟨i, hi, hir⟩)), sub_zero]

/-- For each fixed missing class the `s` coordinates have `p - 1` choices apiece. -/
theorem sum_vacant_residues (p s : ℕ) :
    ∑ a : Fin s → Fin p, ((p : ℝ) - (univ.image a).card) = (p : ℝ) * (p - 1 : ℝ) ^ s := by
  simp_rw [vacant_residues]
  rw [sum_comm]
  have h (r : Fin p) :
      ∑ a : Fin s → Fin p, ∏ i, (1 - if a i = r then (1 : ℝ) else 0) = (p - 1 : ℝ) ^ s := by
    rw [← Fintype.sum_pow (fun t => 1 - if t = r then (1 : ℝ) else 0) s, sum_sub_distrib]
    simp
  simp [h]

theorem sum_singularFactor (hp : 1 < p) (s : ℕ) :
    ∑ a : Fin s → Fin p, singularFactor a = (p : ℝ) ^ s := by
  have hpr : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hdiv (x : ℝ) : 1 - x / p = ((p : ℝ) - x) / p := by
    rw [sub_div, div_self hp0]
  have sum_div (g : (Fin s → Fin p) → ℝ) (c : ℝ) :
      (∑ a, g a) / c = ∑ a, g a / c := by simp only [div_eq_mul_inv, sum_mul]
  simp only [singularFactor, hdiv]
  rw [← sum_div, ← sum_div, sum_vacant_residues, mul_div_cancel_left₀ _ hp0,
    div_pow, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero s (by linarith : (p : ℝ) - 1 ≠ 0))]

/-- Coordinates of a full residue tuple, grouped first by prime. -/
abbrev CRTTuples (P : Finset ℕ) (s : ℕ) := ∀ p : P, Fin s → Fin p.val

def truncatedSingular {P : Finset ℕ} (a : CRTTuples P s) : ℝ :=
  ∏ p : P, singularFactor (a p)

/-- Exact mean on the complete product space, including tuples with repeated entries. -/
theorem truncatedSingular_mean (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (s : ℕ) :
    (∑ a : CRTTuples P s, truncatedSingular a) / (Fintype.card (CRTTuples P s) : ℝ) = 1 := by
  have hcard : (Fintype.card (CRTTuples P s) : ℝ) = ∏ p : P, (p.val : ℝ) ^ s := by
    simp only [CRTTuples, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ,
      Nat.cast_prod, Nat.cast_pow]
  have hpos : 0 < ∏ p : P, (p.val : ℝ) ^ s := by
    apply prod_pos
    intro p _
    exact pow_pos (Nat.cast_pos.mpr (hP p.val p.property).pos) _
  rw [hcard, div_eq_iff hpos.ne', one_mul]
  unfold truncatedSingular
  rw [← Fintype.prod_sum (κ := fun p : P => Fin s → Fin p.val) (fun _ a => singularFactor a)]
  exact prod_congr rfl (fun p _ => sum_singularFactor (hP p.val p.property).one_lt s)

end PrimeGapChains

end
