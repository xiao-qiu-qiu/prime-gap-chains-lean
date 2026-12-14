import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Counting residues in half-open intervals and disjoint unions of intervals. -/

namespace PrimeGapChains.ResidueCount

open Finset

variable {q : ℕ}

/-- A single residue has discrepancy strictly less than one, including empty intervals. -/
theorem Ico_modEq (hq : 0 < q) (a b v : ℕ) :
    |(#{x ∈ Ico a b | x ≡ v [MOD q]} : ℝ) - ((b - a : ℕ) : ℝ) / q| < 1 := by
  by_cases hab : a ≤ b
  · let u := ((a : ℚ) - v) / q
    let w := ((b : ℚ) - v) / q
    have hu : u ≤ w := div_le_div_of_nonneg_right
      (sub_le_sub (by exact_mod_cast hab) le_rfl) (by positivity)
    have hc : (#{x ∈ Ico a b | x ≡ v [MOD q]} : ℤ) = ⌈w⌉ - ⌈u⌉ := by
      rw [Nat.Ico_filter_modEq_card a b hq v, max_eq_left (sub_nonneg.mpr (Int.ceil_mono hu))]
    have he : ((b - a : ℕ) : ℚ) / q = w - u := by
      rw [Nat.cast_sub hab]
      unfold w u
      rw [← sub_div, sub_sub_sub_cancel_right]
    have hrat : |(#{x ∈ Ico a b | x ≡ v [MOD q]} : ℚ) - ((b - a : ℕ) : ℚ) / q| < 1 := by
      rw [← Int.cast_natCast, hc, Int.cast_sub, he]
      apply abs_lt.mpr
      constructor <;> linarith [Int.le_ceil u, Int.ceil_lt_add_one u, Int.le_ceil w, Int.ceil_lt_add_one w]
    simpa using (Rat.cast_lt (K := ℝ)).mpr hrat
  · simp [Ico_eq_empty_of_le (le_of_not_ge hab), Nat.sub_eq_zero_of_le (le_of_not_ge hab)]

theorem Ioc_modEq (hq : 0 < q) (a b v : ℕ) :
    |(#{x ∈ Ioc a b | x ≡ v [MOD q]} : ℝ) - ((b - a : ℕ) : ℝ) / q| < 1 := by
  have e : Ioc a b = Ico (a + 1) (b + 1) := by
    ext x
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [e]
  simpa using Ico_modEq hq (a + 1) (b + 1) v

variable [NeZero q]

def count (S : Finset ℕ) (r : ZMod q) : ℕ := (S.filter fun x : ℕ => (x : ZMod q) = r).card

theorem count_modEq (S : Finset ℕ) (r : ZMod q) :
    count S r = #{x ∈ S | x ≡ r.val [MOD q]} := by
  simp only [count, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]

theorem count_Ico (a b : ℕ) (r : ZMod q) :
    |(count (Ico a b) r : ℝ) - ((Ico a b).card : ℝ) / q| < 1 := by
  rw [count_modEq, Nat.card_Ico]
  exact Ico_modEq (NeZero.pos q) a b r.val

theorem count_Ioc (a b : ℕ) (r : ZMod q) :
    |(count (Ioc a b) r : ℝ) - ((Ioc a b).card : ℝ) / q| < 1 := by
  rw [count_modEq, Nat.card_Ioc]
  exact Ioc_modEq (NeZero.pos q) a b r.val

theorem count_period (a : ℕ) (r : ZMod q) : count (Ico a (a + q)) r = 1 := by
  have h := count_Ico a (a + q) r
  rw [Nat.card_Ico, Nat.add_sub_cancel_left, div_self (by exact_mod_cast NeZero.ne q)] at h
  obtain ⟨hlo, hhi⟩ := abs_lt.mp h
  have h₁ : 0 < count (Ico a (a + q)) r := by
    exact_mod_cast (show (0 : ℝ) < count (Ico a (a + q)) r by linarith)
  have h₂ : count (Ico a (a + q)) r < 2 := by
    exact_mod_cast (show (count (Ico a (a + q)) r : ℝ) < 2 by linarith)
  omega

variable {ι : Type*} {J : Finset ι} {T : ι → Finset ℕ}

omit [NeZero q] in
theorem count_biUnion (hT : (J : Set ι).PairwiseDisjoint T) (r : ZMod q) :
    count (J.biUnion T) r = ∑ j ∈ J, count (T j) r := by
  unfold count
  rw [filter_biUnion]
  exact card_biUnion fun i hi j hj hij => (hT hi hj hij).mono (filter_subset _ _) (filter_subset _ _)

omit [NeZero q] in
theorem discrepancy_biUnion (hT : (J : Set ι).PairwiseDisjoint T) (r : ZMod q)
    (hb : ∀ j ∈ J, |(count (T j) r : ℝ) - ((T j).card : ℝ) / q| ≤ 1) :
    |(count (J.biUnion T) r : ℝ) - ((J.biUnion T).card : ℝ) / q| ≤ J.card := by
  rw [count_biUnion hT, card_biUnion hT, Nat.cast_sum, Nat.cast_sum, div_eq_mul_inv,
    sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [div_eq_mul_inv] at hb
  simpa only [sum_const, nsmul_eq_mul, mul_one] using sum_le_sum (s := J) hb

noncomputable def mass (S : Finset ℕ) (r : ZMod q) : ℝ := (count S r : ℝ) / S.card

theorem mass_sum {S : Finset ℕ} (hS : S.Nonempty) : ∑ r : ZMod q, mass S r = 1 := by
  have hc : ∑ r : ZMod q, count S r = S.card := by
    symm
    simpa [count] using card_eq_sum_card_fiberwise (s := S) (t := univ)
      (f := fun x : ℕ => (x : ZMod q)) (fun _ _ => mem_univ _)
  simp only [mass, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, hc]
  exact mul_inv_cancel₀ (by exact_mod_cast (card_pos.mpr hS).ne')

/-- Reducing the uniform law of a disjoint union of `#J` intervals modulo `q`. -/
theorem mass_l1_biUnion (hT : (J : Set ι).PairwiseDisjoint T) (hS : (J.biUnion T).Nonempty)
    (hb : ∀ r : ZMod q, ∀ j ∈ J, |(count (T j) r : ℝ) - ((T j).card : ℝ) / q| ≤ 1) :
    ∑ r : ZMod q, |mass (J.biUnion T) r - 1 / (q : ℝ)| ≤ (q : ℝ) * J.card / (J.biUnion T).card := by
  have hc : (0 : ℝ) < (J.biUnion T).card := by exact_mod_cast card_pos.mpr hS
  have hr (r : ZMod q) : |mass (J.biUnion T) r - 1 / (q : ℝ)| ≤
      (J.card : ℝ) / (J.biUnion T).card := by
    have h := div_le_div_of_nonneg_right (discrepancy_biUnion hT r (hb r)) hc.le
    have e : mass (J.biUnion T) r - 1 / (q : ℝ) =
        ((count (J.biUnion T) r : ℝ) - ((J.biUnion T).card : ℝ) / q) / (J.biUnion T).card := by
      unfold mass
      field_simp
    rw [e, abs_div, abs_of_pos hc]
    exact h
  simpa [ZMod.card, mul_div_assoc] using sum_le_sum (s := univ) (fun r _ => hr r)

theorem count_intervals (a b : ι → ℕ)
    (hT : (J : Set ι).PairwiseDisjoint fun j => Ico (a j) (b j)) (r : ZMod q) :
    let S := J.biUnion fun j => Ico (a j) (b j)
    |(count S r : ℝ) - (S.card : ℝ) / q| ≤ J.card :=
  discrepancy_biUnion hT r fun j _ => (count_Ico (a j) (b j) r).le

theorem mass_l1_intervals (q : ℕ) [NeZero q] (a b : ι → ℕ)
    (hT : (J : Set ι).PairwiseDisjoint fun j => Ico (a j) (b j))
    (hS : (J.biUnion fun j => Ico (a j) (b j)).Nonempty) :
    let S := J.biUnion fun j => Ico (a j) (b j)
    ∑ r : ZMod q, |mass S r - 1 / (q : ℝ)| ≤ (q : ℝ) * J.card / S.card :=
  mass_l1_biUnion hT hS fun r j _ => (count_Ico (a j) (b j) r).le

end PrimeGapChains.ResidueCount
