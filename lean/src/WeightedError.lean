import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A finite transfer from unweighted to weighted counting errors

The reciprocal sum is bounded by a power of the harmonic sum. For each
prime subset of `q`, the product `d` gives a different factorization `q = d e`.
Allowing all factorizations only increases the bound, even off the squarefree
support. The only inputs to the transfer are bounds for the absolute errors.
-/

open Finset

namespace PrimeGapChains

private theorem primeSubset_bound (b : ℝ) (hb : 0 ≤ b) {N q : ℕ}
    (hq : q ∈ Icc 1 N) :
    (b + 1) ^ q.primeFactors.card / q ≤
      ∑ de ∈ (Icc 1 N ×ˢ Icc 1 N) with de.1 * de.2 = q,
        b ^ de.1.primeFactors.card / de.1 * (de.2 : ℝ)⁻¹ := by
  let f := fun t : Finset ℕ => ((∏ p ∈ t, p), q / ∏ p ∈ t, p)
  have hprime : ∀ t ∈ q.primeFactors.powerset, (f t).1.primeFactors = t := by
    intro t ht
    exact Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)
  have hinj : Set.InjOn f ↑q.primeFactors.powerset := by
    intro t ht u hu he
    rw [← hprime t ht, ← hprime u hu, he]
  have hprod : ∀ t ∈ q.primeFactors.powerset, (f t).1 * (f t).2 = q := by
    intro t ht
    have hd := (prod_dvd_prod_of_subset _ _ (fun p => p) (mem_powerset.mp ht)).trans
      (Nat.prod_primeFactors_dvd q)
    exact Nat.mul_div_cancel' hd
  have hsub : q.primeFactors.powerset.image f ⊆
      (Icc 1 N ×ˢ Icc 1 N).filter (fun de => de.1 * de.2 = q) := by
    intro de hde
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hde
    have h := hprod t ht
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hq
    have hd : (f t).1 ∣ q := ⟨_, h.symm⟩
    have he : (f t).2 ∣ q := ⟨_, h.symm.trans (Nat.mul_comm _ _)⟩
    have hdpos := Nat.pos_of_dvd_of_pos hd hpos
    have hepos := Nat.pos_of_dvd_of_pos he hpos
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hdpos, (Nat.le_of_dvd hpos hd).trans hle⟩,
       mem_Icc.mpr ⟨hepos, (Nat.le_of_dvd hpos he).trans hle⟩⟩, h⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [sum_image hinj, ← sum_pow_mul_eq_add_pow, sum_div]
  apply le_of_eq
  apply sum_congr rfl
  intro t ht
  rw [one_pow, mul_one, hprime t ht, ← hprod t ht, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem reciprocal_harmonic_bound (b N : ℕ) :
    (∑ q ∈ Icc 1 N, (b : ℝ) ^ q.primeFactors.card / q) ≤
      (∑ n ∈ Icc 1 N, (n : ℝ)⁻¹) ^ b := by
  induction b with
  | zero =>
    by_cases hN : N = 0
    · simp [hN]
    rw [pow_zero, sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, Nat.one_le_iff_ne_zero.mpr hN⟩)]
    · simp
    · intro q hq hne
      have hq' : q ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hq).1
      have hn : q.primeFactors.card ≠ 0 := by simp [hq', hne]
      simp [hn]
  | succ b ih =>
    let F := fun de : ℕ × ℕ => (b : ℝ) ^ de.1.primeFactors.card / de.1 * (de.2 : ℝ)⁻¹
    rw [Nat.cast_succ, pow_succ]
    calc
      _ ≤ ∑ q ∈ Icc 1 N, ∑ de ∈ (Icc 1 N ×ˢ Icc 1 N) with de.1 * de.2 = q, F de :=
        sum_le_sum fun _ hq => primeSubset_bound b (Nat.cast_nonneg b) hq
      _ ≤ ∑ de ∈ (Icc 1 N ×ˢ Icc 1 N), F de :=
        sum_fiberwise_le_sum_of_sum_fiber_nonneg fun _ _ => sum_nonneg fun _ _ => by
          dsimp [F]
          positivity
      _ ≤ _ := by
        rw [sum_product]
        simp only [F, ← mul_sum, ← sum_mul]
        exact mul_le_mul_of_nonneg_right ih (sum_nonneg fun _ _ => by positivity)

/-- The bound is valid on any subset of the moduli, including the squarefree ones. -/
theorem reciprocal_log_bound (b : ℕ) {Q : Finset ℕ} {N : ℕ} (hQ : Q ⊆ Icc 1 N) :
    (∑ q ∈ Q, (b : ℝ) ^ q.primeFactors.card / q) ≤ (1 + Real.log N) ^ b := by
  refine (sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => by positivity)).trans ?_
  refine (reciprocal_harmonic_bound b N).trans (pow_le_pow_left₀
    (sum_nonneg fun _ _ => by positivity) ?_ b)
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    using harmonic_le_one_add_log N

/-- Finite Cauchy--Schwarz with the trivial counting bound. `Δ` is the
absolute error, `D` its total budget, and `T` the scale in the pointwise bound. -/
theorem weighted_error_sq (B : ℕ) {Q : Finset ℕ} {N : ℕ} {Δ : ℕ → ℝ} {D T : ℝ}
    (hQ : Q ⊆ Icc 1 N) (hΔ : ∀ q ∈ Q, 0 ≤ Δ q) (hT : 0 ≤ T)
    (hD : (∑ q ∈ Q, Δ q) ≤ D)
    (hpoint : ∀ q ∈ Q, Δ q ≤ T * (1 + 2 ^ q.primeFactors.card) / q) :
    (∑ q ∈ Q, (B : ℝ) ^ q.primeFactors.card * Δ q) ^ 2 ≤
      D * (2 * T * (1 + Real.log N) ^ (2 * B ^ 2)) := by
  let F := fun q : ℕ => ((B : ℝ) ^ q.primeFactors.card) ^ 2 * Δ q
  have hF : ∀ q ∈ Q, 0 ≤ F q := fun q hq => mul_nonneg (sq_nonneg _) (hΔ q hq)
  have hsq : (∑ q ∈ Q, (B : ℝ) ^ q.primeFactors.card * Δ q) ^ 2 ≤
      (∑ q ∈ Q, Δ q) * ∑ q ∈ Q, F q := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul Q hΔ hF
    intro q _
    dsimp [F]
    exact le_of_eq (by ring)
  refine hsq.trans (mul_le_mul hD ?_ (sum_nonneg hF) ((sum_nonneg hΔ).trans hD))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_log_bound (2 * B ^ 2) hQ)
    (show 0 ≤ 2 * T by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  have hw : 1 + (2 : ℝ) ^ q.primeFactors.card ≤ 2 * 2 ^ q.primeFactors.card := by
    linarith only [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := q.primeFactors.card)]
  have h := (hpoint q hq).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw hT) (Nat.cast_nonneg q))
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, pow_right_comm (B : ℝ) 2]
  ring

/-- To save `A` logarithms after multiplication by `L / X`, it suffices
to save `2 B² + 2(A + 1)` logarithms in the unweighted sum. -/
theorem weighted_error_scale (A B : ℕ) {Q : Finset ℕ} {N : ℕ} {Δ : ℕ → ℝ} {X C K L : ℝ}
    (hQ : Q ⊆ Icc 1 N) (hΔ : ∀ q ∈ Q, 0 ≤ Δ q) (hX : 0 < X)
    (hN : Real.log N ≤ L) (hL : 1 ≤ L) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hD : (∑ q ∈ Q, Δ q) ≤ C * X / L ^ (2 * B ^ 2 + 2 * (A + 1)))
    (hpoint : ∀ q ∈ Q, Δ q ≤ K * X * (1 + 2 ^ q.primeFactors.card) / q) :
    L / X * (∑ q ∈ Q, (B : ℝ) ^ q.primeFactors.card * Δ q) ≤
      Real.sqrt (C * (2 * K * 2 ^ (2 * B ^ 2))) / L ^ A := by
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hsq := weighted_error_sq B hQ hΔ (mul_nonneg hK hX.le) hD hpoint
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + Real.log N)
    (show 1 + Real.log N ≤ 2 * L by linarith only [hL,hN]) (2 * B ^ 2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, div_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  rw [mul_pow 2, pow_add, pow_mul L 2 (A + 1), pow_right_comm L 2, pow_succ L A]
  field_simp

theorem weighted_error_log (A B : ℕ) {Q : Finset ℕ} {N : ℕ} {Δ : ℕ → ℝ} {X C K : ℝ}
    (hQ : Q ⊆ Icc 1 N) (hΔ : ∀ q ∈ Q, 0 ≤ Δ q) (hX : 0 < X)
    (hL : 1 ≤ Real.log N) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hD : (∑ q ∈ Q, Δ q) ≤ C * X / Real.log N ^ (2 * B ^ 2 + 2 * (A + 1)))
    (hpoint : ∀ q ∈ Q, Δ q ≤ K * X * (1 + 2 ^ q.primeFactors.card) / q) :
    Real.log N / X * (∑ q ∈ Q, (B : ℝ) ^ q.primeFactors.card * Δ q) ≤
      Real.sqrt (C * (2 * K * 2 ^ (2 * B ^ 2))) / Real.log N ^ A :=
  weighted_error_scale A B hQ hΔ hX le_rfl hL hC hK hD hpoint

end PrimeGapChains
