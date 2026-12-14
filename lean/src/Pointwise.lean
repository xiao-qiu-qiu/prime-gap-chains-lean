import MainTerm
import ResidueCount

open Finset Real AnalyticNumberTheory.PrimeDistribution
namespace PrimeGapChains

theorem totient_lower (q : ℕ) : q ≤ q.totient * 2 ^ q.primeFactors.card := by
  have hp : 0 < ∏ p ∈ q.primeFactors, (p - 1) := by
    apply prod_pos
    exact fun p h => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [← Nat.totient_mul_prod_primeFactors, mul_assoc, ← prod_const, ← prod_mul_distrib]
  apply Nat.mul_le_mul_left
  apply prod_le_prod
  intro p h
  have := (Nat.prime_of_mem_primeFactors h).two_le
  omega

theorem ap_pointwise {X : ℝ} (hx : 2 ≤ X) (hl : 1 ≤ log X) {q : ℕ}
    (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ X) (b : ℕ) :
    |piAP (2*X) q b - piAP X q b - (logIntegral (2*X) - logIntegral X) / q.totient| ≤
      3 * X * (1 + 2 ^ q.primeFactors.card) / q := by
  have hx₀ : 0 < X := by linarith
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hlog : 0 < log X := by linarith
  have hlog₂ := log_pos (show 1 < 2*X by linarith)
  have hmain := mainTerm_bounds hx
  unfold mainTerm at hmain
  have hd : 0 ≤ logIntegral (2*X) - logIntegral X := by
    exact nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ log X / log (2*X)).trans hmain.1)
      (by positivity)
  have hd' : logIntegral (2*X) - logIntegral X ≤ X := by
    have h := hmain.2
    rw [div_mul_eq_mul_div, div_le_iff₀ hx₀] at h
    linarith [le_mul_of_one_le_left hd hl]
  have ht : (q : ℝ) ≤ (q.totient : ℝ) * 2 ^ q.primeFactors.card := by
    exact_mod_cast totient_lower q
  have hli : (logIntegral (2*X) - logIntegral X) / q.totient ≤ X * 2 ^ q.primeFactors.card / q := by
    rw [div_le_div_iff₀ hφ hq₀]
    exact (mul_le_mul hd' ht hq₀.le hx₀.le).trans_eq (by ring)
  have hpi : piAP (2*X) q b ≤ 3 * X / q := by
    have hsub : piAP (2*X) q b ≤ (#{n ∈ Ioc 0 ⌊2*X⌋₊ | n ≡ b [MOD q]} : ℝ) := by
      rw [piAP, primeCountingAP_eq_card_Ioc]
      apply Nat.cast_le.mpr
      apply card_le_card
      intro n hn
      obtain ⟨hn,_,he⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hn,he⟩
    have hc := (abs_lt.mp (ResidueCount.Ioc_modEq hq 0 ⌊2*X⌋₊ b)).2
    rw [Nat.sub_zero] at hc
    have he := div_le_div_of_nonneg_right (Nat.floor_le (show 0 ≤ 2*X by positivity)) hq₀.le
    have ho : 1 ≤ X / q := (one_le_div hq₀).mpr hqx
    linarith [show 3 * X / q = 2*X / q + X / q by ring]
  have ha := piAP_mono (q := q) (a := b) (show X ≤ 2*X by linarith)
  have hb := piAP_nonneg X q b
  have hc : 0 ≤ X * 2 ^ q.primeFactors.card / (q : ℝ) := by positivity
  have he : 3 * X * (1 + 2 ^ q.primeFactors.card) / q =
      3 * X / q + 3 * (X * 2 ^ q.primeFactors.card / q) := by ring
  rw [he]
  exact abs_le.mpr ⟨by linarith,by linarith [div_nonneg hd hφ.le]⟩

end PrimeGapChains
