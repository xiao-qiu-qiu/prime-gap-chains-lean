import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Boundary mass of a finite product of unnormalized Poisson weights. -/

open Finset
noncomputable section
namespace PrimeGapChains

def poissonMass (t : ℝ) (n : ℕ) : ℝ := t ^ n / n.factorial

theorem poissonMass_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ poissonMass t n := by
  unfold poissonMass
  positivity

theorem poissonMass_succ (t : ℝ) (n : ℕ) :
    poissonMass t (n + 1) = t / (n + 1) * poissonMass t n := by
  rw [poissonMass, poissonMass, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    div_mul_div_comm, pow_succ, mul_comm t]

theorem poissonMass_shift {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 2 * t ≤ n + 1) (M : ℕ) :
    poissonMass t (n + M) ≤ (1 / 2 : ℝ) ^ M * poissonMass t n := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hratio : t / ((n + M : ℕ) + 1 : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num), Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) M]
    rw [← Nat.add_assoc, poissonMass_succ, pow_succ', mul_assoc]
    exact mul_le_mul hratio ih (poissonMass_nonneg ht _) (by norm_num)

variable {ι : Type*} [Fintype ι]

def boxMass (t : ι → ℝ) (n : ι → ℕ) : ℝ := ∏ i, poissonMass (t i) (n i)

theorem boxMass_nonneg {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (n : ι → ℕ) : 0 ≤ boxMass t n :=
  prod_nonneg fun i _ => poissonMass_nonneg (ht i) _

@[simp] theorem boxMass_zero (t : ι → ℝ) : boxMass t 0 = 1 := by
  simp [boxMass, poissonMass]

variable [DecidableEq ι] {d : ι → ℕ} {t : ι → ℝ} {M : ℕ}

def degreeBox (d : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun i => range (d i + 1)

theorem mem_degreeBox {n : ι → ℕ} : n ∈ degreeBox d ↔ ∀ i, n i ≤ d i := by
  simp [degreeBox, Fintype.mem_piFinset, Nat.lt_succ_iff]

theorem boxMass_sum_pos (ht : ∀ i, 0 ≤ t i) (d : ι → ℕ) :
    0 < ∑ n ∈ degreeBox d, boxMass t n := by
  have h0 : (0 : ι → ℕ) ∈ degreeBox d := mem_degreeBox.mpr fun _ => Nat.zero_le _
  exact lt_of_lt_of_le (by simp : 0 < boxMass t 0)
    (single_le_sum (fun n _ => boxMass_nonneg ht n) h0)

private def lowerDegree (i : ι) (M : ℕ) (n : ι → ℕ) : ι → ℕ :=
  Function.update n i (n i - M)

omit [Fintype ι] [DecidableEq ι] in
private theorem boundary_lower {i : ι} {n : ι → ℕ} (ht : 0 ≤ t i)
    (hd : 2 * t i + M + 2 ≤ (d i : ℝ)) (hn : ¬ n i + 2 ≤ d i) :
    M ≤ n i ∧ 2 * t i ≤ ((n i - M : ℕ) : ℝ) + 1 := by
  have hdi : (d i : ℝ) ≤ n i + 1 := by exact_mod_cast (by omega : d i ≤ n i + 1)
  have hm : M ≤ n i := by exact_mod_cast (show (M : ℝ) ≤ n i by linarith)
  rw [Nat.cast_sub hm]
  exact ⟨hm, by linarith⟩

private theorem boundary_mass_le (ht : ∀ i, 0 ≤ t i) (i : ι)
    (hd : 2 * t i + M + 2 ≤ (d i : ℝ)) (n : ι → ℕ) (hn : ¬ n i + 2 ≤ d i) :
    boxMass t n ≤ (1 / 2 : ℝ) ^ M * boxMass t (lowerDegree i M n) := by
  obtain ⟨hm, hb⟩ := boundary_lower (ht i) hd hn
  have h := poissonMass_shift (ht i) hb M
  rw [Nat.sub_add_cancel hm] at h
  have he : (∏ j ∈ univ.erase i, poissonMass (t j) (lowerDegree i M n j)) =
      ∏ j ∈ univ.erase i, poissonMass (t j) (n j) := by
    refine prod_congr rfl fun j hj => ?_
    simp [lowerDegree, Function.update_of_ne (ne_of_mem_erase hj)]
  unfold boxMass
  rw [← mul_prod_erase _ (fun j => poissonMass (t j) (n j)) (mem_univ i),
    ← mul_prod_erase _ (fun j => poissonMass (t j) (lowerDegree i M n j)) (mem_univ i),
    he, ← mul_assoc]
  simp only [lowerDegree, Function.update_self]
  exact mul_le_mul_of_nonneg_right h (prod_nonneg fun j _ => poissonMass_nonneg (ht j) _)

theorem boxMass_boundary_coord (ht : ∀ i, 0 ≤ t i) (i : ι)
    (hd : 2 * t i + M + 2 ≤ (d i : ℝ)) :
    (∑ n ∈ degreeBox d with ¬ n i + 2 ≤ d i, boxMass t n) ≤
      (1 / 2 : ℝ) ^ M * ∑ n ∈ degreeBox d, boxMass t n := by
  let B := (degreeBox d).filter fun n => ¬ n i + 2 ≤ d i
  have hm (n : ι → ℕ) (hn : n ∈ B) : M ≤ n i :=
    (boundary_lower (ht i) hd (mem_filter.mp hn).2).1
  have hi : Set.InjOn (lowerDegree i M) ↑B := by
    intro n hn m hm' he
    funext j
    have hj := congrFun he j
    by_cases h : j = i
    · subst j
      simp only [lowerDegree, Function.update_self] at hj
      have := hm n hn
      have := hm m hm'
      omega
    · simpa [lowerDegree, Function.update_of_ne h] using hj
  have hsub : B.image (lowerDegree i M) ⊆ degreeBox d := by
    intro m hm'
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm'
    have hn' := mem_degreeBox.mp (mem_filter.mp hn).1
    refine mem_degreeBox.mpr fun j => ?_
    by_cases h : j = i
    · subst j
      simpa [lowerDegree] using (Nat.sub_le (n i) M).trans (hn' i)
    · simpa [lowerDegree, Function.update_of_ne h] using hn' j
  calc
    _ ≤ ∑ n ∈ B, (1 / 2 : ℝ) ^ M * boxMass t (lowerDegree i M n) :=
      sum_le_sum fun n hn => boundary_mass_le ht i hd n (mem_filter.mp hn).2
    _ = (1 / 2 : ℝ) ^ M * ∑ m ∈ B.image (lowerDegree i M), boxMass t m := by
      rw [sum_image hi, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => boxMass_nonneg ht n) (by positivity)

theorem boxMass_boundary (ht : ∀ i, 0 ≤ t i) (hd : ∀ i, 2 * t i + M + 2 ≤ (d i : ℝ)) :
    (∑ n ∈ degreeBox d with ¬∀ i, n i + 2 ≤ d i, boxMass t n) ≤
      (Fintype.card ι : ℝ) * (1 / 2 : ℝ) ^ M * ∑ n ∈ degreeBox d, boxMass t n := by
  calc
    _ ≤ ∑ i, ∑ n ∈ degreeBox d with ¬ n i + 2 ≤ d i, boxMass t n := by
      simp only [sum_filter]
      rw [sum_comm (s := univ)]
      refine sum_le_sum fun n _ => ?_
      have hnn (i : ι) (_ : i ∈ univ) :
          0 ≤ if ¬ n i + 2 ≤ d i then boxMass t n else 0 := by
        split
        · exact boxMass_nonneg ht n
        · exact le_rfl
      split
      next h =>
        obtain ⟨i, hi⟩ := not_forall.mp h
        simpa [hi] using single_le_sum hnn (mem_univ i)
      next => exact sum_nonneg hnn
    _ ≤ ∑ _i : ι, (1 / 2 : ℝ) ^ M * ∑ n ∈ degreeBox d, boxMass t n :=
      sum_le_sum fun i _ => boxMass_boundary_coord ht i (hd i)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

end PrimeGapChains
