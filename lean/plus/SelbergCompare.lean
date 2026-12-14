import SelbergSift
import RoughHarmonic

open Finset Real Filter
open scoped Topology
noncomputable section
namespace PrimeGapChains

private theorem phi_terms {w z : ℝ} (hw : 2 ≤ w) {d : ℕ}
    (hd : d ∣ siftModulus w z) :
    (phiSieve hw z).selbergTerms d = ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)⁻¹ := by
  rw [BoundingSieve.selbergTerms_apply, ← (phiSieve hw z).prod_primeFactors_nu hd,
    ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have h := hw.trans_lt (mem_siftPrimes.mp (sift_prime_of_dvd hp (hpd.trans hd))).2.1
  change inversePhi p * (1 - inversePhi p)⁻¹ = _
  rw [inversePhi_prime hp, ← mul_inv, mul_sub, mul_one, mul_inv_cancel₀ (by linarith)]
  congr 1
  ring

theorem primeFactors_log_le {d : ℕ} (hd : Squarefree d) :
    d.primeFactors.card * log 2 ≤ log d := by
  rw [← Real.log_pow]
  refine log_le_log (by positivity) ?_
  have h : 2 ^ d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p := by
    rw [← prod_const]
    exact Finset.prod_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
  rw [Nat.prod_primeFactors_of_squarefree hd] at h
  exact_mod_cast h

private theorem phi_term_bound {w z X : ℝ} {d : ℕ} (hw : 4 ≤ w) (hd : d ∣ siftModulus w z)
    (hdx : (d : ℝ) ≤ X) :
    (phiSieve (by linarith : 2 ≤ w) z).selbergTerms d ≤
      exp (log X / log 2 * (4 / w)) * (1 / d) := by
  have hs := Squarefree.squarefree_of_dvd hd (siftModulus_squarefree w z)
  have hpos := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero hs.ne_zero)
  have hwp : 0 < w := by linarith
  rw [phi_terms _ hd, mul_one_div, le_div_iff₀ hpos]
  calc
    _ = ∏ p ∈ d.primeFactors, (((p : ℝ) - 2)⁻¹ * p) := by
      rw [prod_mul_distrib, ← Nat.cast_prod (fun p => p) d.primeFactors,
        Nat.prod_primeFactors_of_squarefree hs]
    _ ≤ ∏ _p ∈ d.primeFactors, exp (4 / w) := by
      refine prod_le_prod₀ ?_ ?_
      · intro p hp
        have h := (mem_siftPrimes.mp (sift_prime_of_dvd (Nat.prime_of_mem_primeFactors hp)
          ((Nat.dvd_of_mem_primeFactors hp).trans hd))).2.1
        exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Nat.cast_nonneg _)
      intro p hp
      have h := (mem_siftPrimes.mp (sift_prime_of_dvd (Nat.prime_of_mem_primeFactors hp)
        ((Nat.dvd_of_mem_primeFactors hp).trans hd))).2.1
      refine le_trans ?_ (add_one_le_exp (4 / w))
      rw [inv_mul_le_iff₀ (by linarith : 0 < (p : ℝ) - 2)]
      field_simp
      linarith
    _ ≤ _ := by
      rw [prod_const, ← Real.exp_nat_mul, Real.exp_le_exp]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mpr
        ((primeFactors_log_le hs).trans (log_le_log hpos hdx))

theorem shortSelbergMass_le {X w z R : ℝ} (hw : 4 ≤ w) (hr : R ≤ X) :
    shortSelbergMass (phiSieve (by linarith : 2 ≤ w) z) R ≤
      exp (log X / log 2 * (4 / w)) * roughHarmonic w R := by
  unfold shortSelbergMass roughHarmonic
  rw [mul_sum]
  refine (sum_le_sum fun d hd => phi_term_bound hw
    (z := z) (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) ((mem_filter.mp hd).2.trans hr)).trans
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
  intro d hd
  obtain ⟨hd,hR⟩ := mem_filter.mp hd
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_floor hR⟩,?_⟩
  intro p hp
  exact (mem_siftPrimes.mp (sift_prime_of_dvd (Nat.prime_of_mem_primeFactors hp)
    ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hd)))).2.1

theorem eventually_logpow_ge (C : ℕ) (hC : 2 ≤ C) :
    ∀ᶠ X : ℝ in atTop, 4 ≤ log X ^ C := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 2)] with X h
  exact le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2)
    ((pow_le_pow_left₀ (by norm_num) h 2).trans (pow_le_pow_right₀ (by linarith) hC))

theorem selberg_factor_limit (C : ℕ) (hC : 2 ≤ C) :
    Tendsto (fun X : ℝ => exp (log X / log 2 * (4 / log X ^ C))) atTop (𝓝 1) := by
  have he : Tendsto (fun X : ℝ => log X / log 2 * (4 / log X ^ C)) atTop (𝓝 0) := by
    have ht := tendsto_log_atTop.inv_tendsto_atTop.const_mul (4 / log 2)
    rw [mul_zero] at ht
    have h₂ := log_pos (by norm_num : (1 : ℝ) < 2)
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [eventually_gt_atTop 1] with X hx
      have := log_pos hx
      positivity
    filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X h
    have hl := zero_lt_one.trans_le h
    refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by positivity)
        (pow_le_pow_right₀ h hC)) (by positivity : 0 ≤ log X / log 2)) ?_
    change _ ≤ 4 / log 2 * (log X)⁻¹
    exact le_of_eq (by field_simp)
  simpa using he.rexp

end PrimeGapChains
