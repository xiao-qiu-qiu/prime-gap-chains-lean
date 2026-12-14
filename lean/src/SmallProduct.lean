import LocalVariation
import AnalyticNumberTheory.PrimeDistribution.Chebyshev

/-! Perturbing the small-prime product without dividing by a local density. -/

noncomputable section
namespace PrimeGapChains.LocalFactors

open Finset Real AnalyticNumberTheory.PrimeDistribution

theorem norm_prod_difference {ι : Type*} (s : Finset ι) (f g : ι → ℂ) (B : ι → ℝ)
    (hB : ∀ i ∈ s, 1 ≤ B i) (hf : ∀ i ∈ s, ‖f i‖ ≤ B i) (hg : ∀ i ∈ s, ‖g i‖ ≤ B i) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ (∏ i ∈ s, B i) * ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : s ⊆ insert i s := subset_insert _ _
    have hb := hB i (mem_insert_self ..)
    have hp := ih (fun j hj => hB j (hs hj)) (fun j hj => hf j (hs hj)) (fun j hj => hg j (hs hj))
    have hprod : ‖∏ j ∈ s, g j‖ ≤ ∏ j ∈ s, B j :=
      (Finset.norm_prod_le _ _).trans (prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun j hj => hg j (hs hj)))
    have hprod' := (norm_nonneg _).trans hprod
    rw [prod_insert hi, prod_insert hi, prod_insert hi, sum_insert hi,
      show ∀ x y : ℂ, f i * x - g i * y = f i * (x - y) + (f i - g i) * y by intros; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul (hf i (mem_insert_self ..)) hp (norm_nonneg _) (by linarith))
      (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg (norm_nonneg (f i - g i)) hprod')]

def reciprocalConstant : ℝ :=
  |meisselMertensConstant| + 2 * mertensOneBound / log 2

theorem prime_product_bound {T C : ℝ} (hT : 2 ≤ T) (hC : 0 ≤ C) :
    (∏ p ∈ Nat.primesLE ⌊T⌋₊, (1 + C / p)) ≤
      exp (C * reciprocalConstant) * (1 + log T) ^ ⌈C⌉₊ := by
  have hl2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hlT := log_pos (one_lt_two.trans_le hT)
  have hsum : (∑ p ∈ Nat.primesLE ⌊T⌋₊, (p : ℝ)⁻¹) ≤ reciprocalConstant + log (1 + log T) := by
    have h := (abs_le.mp (abs_mertens_two_sub_le hT)).2
    have hm := div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) mertensOneBound_pos.le) hl2
        (log_le_log zero_lt_two hT)
    unfold reciprocalConstant
    linarith only [h, hm, le_abs_self meisselMertensConstant,
      log_le_log hlT (show log T ≤ 1 + log T by linarith)]
  calc
    _ ≤ ∏ p ∈ Nat.primesLE ⌊T⌋₊, exp (C * (p : ℝ)⁻¹) := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p _
      rw [div_eq_mul_inv, add_comm]
      exact add_one_le_exp _
    _ = exp (C * ∑ p ∈ Nat.primesLE ⌊T⌋₊, (p : ℝ)⁻¹) := by rw [mul_sum, Real.exp_sum]
    _ ≤ exp (C * reciprocalConstant + ⌈C⌉₊ * log (1 + log T)) := by
      apply exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left hsum hC).trans (by
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
          (log_nonneg (by linarith))))
    _ = _ := by rw [exp_add, exp_nat_mul, exp_log (by positivity)]

def smallProductConstant (M : ℕ) : ℝ :=
  exp (variationConstant M * reciprocalConstant) * (4 * M * variationConstant M) *
    (1 + mertensOneBound)

def smallProductExponent (M : ℕ) : ℕ := ⌈variationConstant M⌉₊ + 1

theorem smallProductConstant_nonneg (M : ℕ) : 0 ≤ smallProductConstant M := by
  have := variationConstant_pos M
  have := mertensOneBound_pos
  unfold smallProductConstant
  positivity

theorem small_product_difference {M : ℕ} {T L : ℝ} (hT : 2 ≤ T) (hL : 1 ≤ L)
    (f g : ℕ → ℂ)
    (hf : ∀ p ∈ Nat.primesLE ⌊T⌋₊, ‖f p‖ ≤ 1 + variationConstant M / p)
    (hg : ∀ p ∈ Nat.primesLE ⌊T⌋₊, ‖g p‖ ≤ 1 + variationConstant M / p)
    (hd : ∀ p ∈ Nat.primesLE ⌊T⌋₊, ‖f p - g p‖ ≤
      (4 * M * variationConstant M) * log p / (√L * p)) :
    ‖(∏ p ∈ Nat.primesLE ⌊T⌋₊, f p) - ∏ p ∈ Nat.primesLE ⌊T⌋₊, g p‖ ≤
      smallProductConstant M * (1 + log T) ^ smallProductExponent M / √L := by
  have hC := variationConstant_pos M
  have hl := log_pos (one_lt_two.trans_le hT)
  have hM := mertensOneBound_pos
  have hsum : (∑ p ∈ Nat.primesLE ⌊T⌋₊, log p / p) ≤ (1 + mertensOneBound) * (1 + log T) := by
    have ht := (abs_le.mp (abs_mertens_one_sub_log_le (one_lt_two.le.trans hT))).2
    linarith only [ht, mul_pos hM hl]
  have hd' : (∑ p ∈ Nat.primesLE ⌊T⌋₊, ‖f p - g p‖) ≤
      (4 * M * variationConstant M / √L) * ((1 + mertensOneBound) * (1 + log T)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun p hp => (hd p hp).trans_eq (by ring)
  refine (norm_prod_difference _ f g (fun p => 1 + variationConstant M / p)
    (fun _ _ => le_add_of_nonneg_right (by positivity)) hf hg).trans ?_
  refine (mul_le_mul (prime_product_bound hT hC.le) hd' (sum_nonneg fun _ _ => norm_nonneg _)
    (by positivity)).trans_eq ?_
  rw [smallProductExponent, pow_succ, smallProductConstant]
  ring

variable {ι α β : Type*} [DecidableEq ι] [DecidableEq α] [DecidableEq β]

/-- The cutoff `T` may be chosen as `(2 H + 2) * L`. The estimates are independent
of the residue coincidences and of the location of the optional marked class. -/
theorem small_product_variation {Γ : Finset ι} (b : ι → α) (r : ℕ → ι → β)
    (D : ℕ → Finset β) {T L : ℝ} (hT : 2 ≤ T) (hL : 1 ≤ L)
    (hd : ∀ p ∈ Nat.primesLE ⌊T⌋₊, (D p).card ≤ 1)
    {u : ι → ℝ} (hu : ∀ i ∈ Γ, |u i| ≤ √L) :
    ‖(∏ p ∈ Nat.primesLE ⌊T⌋₊,
      P p Γ (r p) (D p) (weight p (frequency L u)) / B p Γ b (weight p (frequency L u))) -
      ∏ p ∈ Nat.primesLE ⌊T⌋₊, P p Γ (r p) (D p) (fun _ => 1) / B p Γ b (fun _ => 1)‖ ≤
      smallProductConstant Γ.card * (1 + log T) ^ smallProductExponent Γ.card / √L := by
  apply small_product_difference hT hL
  · intro p hp
    exact quotient_norm_cpow b (r p) (Nat.two_le_of_mem_primesLE hp) (hd p hp)
      (fun i hi => (frequency_bounds hL (hu i hi)).1)
  · intro p hp
    exact quotient_norm b (r p) (Nat.two_le_of_mem_primesLE hp) (hd p hp) (by simp)
  · intro p hp
    exact quotient_variation_frequency b (r p) (Nat.two_le_of_mem_primesLE hp) (hd p hp) hL hu

end PrimeGapChains.LocalFactors
