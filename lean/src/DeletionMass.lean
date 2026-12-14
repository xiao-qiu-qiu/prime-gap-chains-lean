import DeletionCoefficients
import Mathlib.Tactic.Ring

/-! Coefficient deletion on a degree box and the loss of mass at its boundary. -/

open Finset
noncomputable section

namespace PrimeGapChains

variable {J : Type*} [Fintype J] [DecidableEq J] {d n : J → ℕ} {a w : J → ℝ} {q M : ℕ}

private theorem powerCoeff_succ (a : J → ℝ) (i : J)
    (h : n + Pi.single i 1 ∈ degreeBox d) :
    powerCoeff d a (n + Pi.single i 1) = powerCoeff d a n * a i := by
  have hn : n ∈ degreeBox d := by
    refine mem_degreeBox.mpr fun j => ?_
    exact (Nat.le_add_right (n j) _).trans (mem_degreeBox.mp h j)
  rw [powerCoeff, ite_eq_left h, powerCoeff, ite_eq_left hn]
  simp only [Pi.add_apply, pow_add, prod_mul_distrib]
  apply congrArg (fun z : ℝ => (∏ j, a j ^ n j) * z)
  rw [prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem powerCoeff_succ_le (d : J → ℕ) (a : J → ℝ) (n : J → ℕ) (i : J) :
    |powerCoeff d a (n + Pi.single i 1)| ≤ |powerCoeff d a n| * |a i| := by
  by_cases h : n + Pi.single i 1 ∈ degreeBox d
  · rw [powerCoeff_succ a i h, abs_mul]
  · rw [powerCoeff, ite_eq_right h, abs_zero]
    positivity

theorem deleteCoeff_power_interior (T : Finset J) (a : J → ℝ) (q : ℕ)
    (hn : ∀ i, n i + q ≤ d i) :
    (deleteCoeff T)^[q] (powerCoeff d a) n = powerCoeff d a n * (1 + ∑ i ∈ T, a i) ^ q := by
  induction q generalizing n with
  | zero => simp
  | succ q ih =>
    have hbase (j : J) : n j + q ≤ d j := by have := hn j; omega
    have hshift (i j : J) : (n + Pi.single i 1 : J → ℕ) j + q ≤ d j := by
      have := hn j
      by_cases h : j = i
      · subst j
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simpa [Pi.single_eq_of_ne h] using hbase j
    have he (i : J) : (deleteCoeff T)^[q] (powerCoeff d a) (n + Pi.single i 1) =
        powerCoeff d a n * a i * (1 + ∑ j ∈ T, a j) ^ q := by
      rw [ih (hshift i), powerCoeff_succ a i (mem_degreeBox.mpr
        fun j => (Nat.le_add_right _ q).trans (hshift i j))]
    rw [Function.iterate_succ_apply', deleteCoeff, ih hbase, pow_succ]
    simp_rw [he]
    rw [← sum_mul, ← mul_sum]
    ring

theorem deleteCoeff_power_le (T : Finset J) (d : J → ℕ) (a : J → ℝ) (q : ℕ) (n : J → ℕ) :
    |(deleteCoeff T)^[q] (powerCoeff d a) n| ≤
      |powerCoeff d a n| * (1 + ∑ i ∈ T, |a i|) ^ q := by
  induction q generalizing n with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', deleteCoeff]
    let A := 1 + ∑ i ∈ T, |a i|
    have hb (i : J) : |(deleteCoeff T)^[q] (powerCoeff d a) (n + Pi.single i 1)| ≤
        |powerCoeff d a n| * |a i| * A ^ q :=
      (ih _).trans (mul_le_mul_of_nonneg_right (powerCoeff_succ_le d a n i)
        (by positivity))
    refine (abs_add_le _ _).trans ((add_le_add (ih n)
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hb i))).trans_eq ?_)
    rw [← sum_mul, ← mul_sum, pow_succ]
    unfold A
    ring

theorem deleteCoeff_power_outside (T : Finset J) (a : J → ℝ) (q : ℕ)
    (hn : n ∉ degreeBox d) : (deleteCoeff T)^[q] (powerCoeff d a) n = 0 := by
  have h := deleteCoeff_power_le T d a q n
  have he : powerCoeff d a n = 0 := ite_eq_right hn
  simpa [he] using h

theorem powerCoeff_boxMass (a w : J → ℝ) (hn : n ∈ degreeBox d) :
    powerCoeff d a n ^ 2 * boxMass w n = boxMass (fun i => a i ^ 2 * w i) n := by
  rw [powerCoeff, ite_eq_left hn, ← prod_pow, boxMass, boxMass, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [poissonMass, poissonMass, mul_pow, pow_right_comm, mul_div_assoc]

theorem coeffMass_powerCoeff (w : J → ℝ) (d : J → ℕ) (a : J → ℝ) :
    coeffMass w d (powerCoeff d a) = ∑ n ∈ degreeBox d, boxMass (fun i => a i ^ 2 * w i) n :=
  sum_congr rfl fun _ hn => powerCoeff_boxMass a w hn

theorem coeffMass_powerCoeff_pos (hw : ∀ i, 0 ≤ w i) (d : J → ℕ) (a : J → ℝ) :
    0 < coeffMass w d (powerCoeff d a) := by
  rw [coeffMass_powerCoeff]
  exact boxMass_sum_pos (fun i => mul_nonneg (sq_nonneg _) (hw i)) d

private theorem mass_point_error (T : Finset J) (a : J → ℝ) (q : ℕ) (hw : ∀ i, 0 ≤ w i)
    (hn : n ∈ degreeBox d) :
    |((deleteCoeff T)^[q] (powerCoeff d a) n) ^ 2 * boxMass w n -
      (1 + ∑ i ∈ T, a i) ^ (2 * q) * (powerCoeff d a n ^ 2 * boxMass w n)| ≤
      2 * (1 + ∑ i ∈ T, |a i|) ^ (2 * q) * boxMass (fun i => a i ^ 2 * w i) n := by
  let A := 1 + ∑ i ∈ T, |a i|
  have ha : |1 + ∑ i ∈ T, a i| ≤ A :=
    (abs_add_le _ _).trans (add_le_add (by simp) (abs_sum_le_sum_abs _ _))
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (deleteCoeff_power_le T d a q n) 2
  rw [sq_abs, mul_pow, sq_abs, ← pow_mul, Nat.mul_comm q] at h1
  have h2 := pow_le_pow_left₀ (abs_nonneg _) ha (2 * q)
  rw [← abs_pow] at h2
  have hw' := boxMass_nonneg hw n
  rw [← powerCoeff_boxMass a w hn]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hw', abs_mul,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) hw')]
  exact (add_le_add (mul_le_mul_of_nonneg_right h1 hw')
    (mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg _) hw'))).trans_eq
      (by unfold A; ring)

theorem coeffMass_delete_ratio (T : Finset J) (hq : q ≤ 2) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, 2 * (a i ^ 2 * w i) + (M : ℝ) + 2 ≤ d i) :
    |coeffMass w d ((deleteCoeff T)^[q] (powerCoeff d a)) / coeffMass w d (powerCoeff d a) -
      (1 + ∑ i ∈ T, a i) ^ (2 * q)| ≤
      2 * (1 + ∑ i ∈ T, |a i|) ^ (2 * q) * Fintype.card J * (1 / 2 : ℝ) ^ M := by
  let B := 2 * (1 + ∑ i ∈ T, |a i|) ^ (2 * q)
  let t := fun i => a i ^ 2 * w i
  have ht (i : J) : 0 ≤ t i := mul_nonneg (sq_nonneg _) (hw i)
  have hp := coeffMass_powerCoeff_pos hw d a
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp,
    mul_comm (coeffMass w d (powerCoeff d a)) ((1 + ∑ i ∈ T, a i) ^ (2 * q))]
  have he : (∑ n ∈ degreeBox d with ¬∀ i, n i + 2 ≤ d i, boxMass t n) ≤
      (Fintype.card J : ℝ) * (1 / 2 : ℝ) ^ M * coeffMass w d (powerCoeff d a) := by
    rw [coeffMass_powerCoeff]
    exact boxMass_boundary ht hd
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he (by unfold B; positivity : 0 ≤ B)).trans_eq
    (by unfold B; ring))
  unfold coeffMass
  rw [mul_sum, ← sum_sub_distrib, sum_filter, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
  split
  next => exact mass_point_error T a q hw hn
  next h =>
    have hi (i : J) : n i + q ≤ d i := (Nat.add_le_add_left hq _).trans (not_not.mp h i)
    rw [deleteCoeff_power_interior T a q hi, mul_pow, ← pow_mul, Nat.mul_comm q]
    ring_nf
    simp

end PrimeGapChains
