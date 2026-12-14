import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A lower bound for the model second moment of any short divisor sum. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
namespace PrimeGapChains

private theorem mu_divisor_sum (n : ℕ) :
    ∑ l ∈ n.divisors, (μ l : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (coe_zeta_mul_coe_moebius (R := ℝ))
  simpa only [coe_zeta_mul_apply, ArithmeticFunction.one_apply, intCoe_apply] using h

private theorem mu_diagonal (s : BoundingSieve) (w : ℕ → ℝ) (hw : w 1 = 1) :
    (∑ l ∈ s.prodPrimes.divisors, (μ l : ℝ) *
      ∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) = 1 := by
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  have hP : s.prodPrimes ≠ 0 := s.prodPrimes_ne_zero
  have h (d : ℕ) (hd : d ∈ s.prodPrimes.divisors) :
      s.prodPrimes.divisors.filter (· ∣ d) = d.divisors := by
    have hd₀ := (s.squarefree_of_mem_divisors_prodPrimes hd).ne_zero
    ext l
    simp only [mem_filter, Nat.mem_divisors, hP, hd₀, ne_eq, not_false_eq_true, and_true]
    exact and_iff_right_of_imp fun hld => hld.trans (Nat.dvd_of_mem_divisors hd)
  simp_rw [← sum_filter, ← sum_mul]
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors,
        (if d = 1 then (1:ℝ) else 0) * (s.nu d * w d) := by
      refine sum_congr rfl fun d hd => ?_
      rw [h d hd, mu_divisor_sum]
    _ = 1 := by
      simp [ite_mul, Nat.mem_divisors, hP, hw, s.nu_mult.map_one]

def shortSelbergMass (s : BoundingSieve) (R : ℝ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ => (l:ℝ) ≤ R), s.selbergTerms l

theorem selberg_floor (s : BoundingSieve) (w : ℕ → ℝ) (R : ℝ)
    (hw : w 1 = 1) (hs : ∀ d : ℕ, R < d → w d = 0) :
    1 / shortSelbergMass s R ≤ s.mainSum (BoundingSieve.lambdaSquared w) := by
  let y (l : ℕ) := ∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0
  let L := s.prodPrimes.divisors.filter fun l : ℕ => (l:ℝ) ≤ R
  have hsub : L ⊆ s.prodPrimes.divisors := filter_subset _ _
  have hlin : ∑ l ∈ L, (μ l : ℝ) * y l = 1 := by
    refine (sum_subset hsub ?_).trans (mu_diagonal s w hw)
    intro l hl hn
    have hR : R < l := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hl,h⟩)
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun d hd => ?_
    split
    next hld =>
      have hle := Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) hld
      rw [hs d (hR.trans_le (Nat.cast_le.mpr hle)), mul_zero]
    next => rfl
  have hpos (l : ℕ) (hl : l ∈ s.prodPrimes.divisors) : 0 < s.selbergTerms l :=
    s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)
  have h := sq_sum_div_le_sum_sq_div L (fun l => (μ l : ℝ) * y l)
    (g := fun l => s.selbergTerms l) (fun l hl => hpos l (hsub hl))
  rw [hlin,one_pow] at h
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  apply h.trans
  refine le_trans (le_of_eq (b := ∑ l ∈ L, (s.selbergTerms l)⁻¹ * y l ^ 2)
    (sum_congr rfl ?_)) (sum_le_sum_of_subset_of_nonneg hsub fun l hl _ =>
      mul_nonneg (inv_nonneg.mpr (hpos l hl).le) (sq_nonneg _))
  intro l hl
  have hm : (μ l : ℝ) ^ 2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree
      (s.squarefree_of_mem_divisors_prodPrimes (hsub hl))
  rw [mul_pow, hm, one_mul, div_eq_mul_inv, mul_comm]

end PrimeGapChains
