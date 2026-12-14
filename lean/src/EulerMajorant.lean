import EulerExpansion
import ZetaPole
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-! Uniform bounds for the absolute finite Euler expansion at unrestricted frequencies. -/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace PrimeGapChains.EulerExpansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℕ} {p : ℕ} {L : ℝ}

def exponent (ι : Type*) [Fintype ι] : ℕ := 2 * 2 ^ Fintype.card ι

omit [Fintype ι] [DecidableEq ι] in
private theorem weight_bound (hp : p.Prime) {z : ι → ℂ} (hz : ∀ i, (z i).re = 1 / L)
    (hL : 0 < L) {S : Finset ι} (hS : S.Nonempty) :
    ‖LocalFactors.weight p z S‖ ≤ (p : ℝ) ^ (-(1 / L)) := by
  rw [LocalFactors.weight, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, Complex.re_sum]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le)
  apply neg_le_neg
  simp only [hz, sum_const, nsmul_eq_mul]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast card_pos.mpr hS)

private theorem nonempty_term_bound (hp : p.Prime) (b : ι → ℕ) (m : Option ℕ)
    {z : ι → ℂ} (hz : ∀ i, (z i).re = 1 / L) (hL : 0 < L) {S : Finset ι}
    (hS : S ∈ LocalFactors.admissible univ (fun i => b i % p) (excluded m p)) :
    ‖localTerm b m z p S‖ ≤ 2 * (p : ℝ) ^ (-(1 + 1 / L)) := by
  have hs := (LocalFactors.mem_admissible.mp hS).1
  have hm : S ∈ allowed b m p := mem_insert_of_mem hS
  have hd : ((excluded m p).card : ℝ) ≤ 1 := by cases m <;> simp [excluded]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hden : ‖((p : ℂ) - (excluded m p).card)⁻¹‖ ≤ 2 / (p : ℝ) := by
    have h := norm_sub_norm_le (p : ℂ) ((excluded m p).card : ℂ)
    rw [Complex.norm_natCast, Complex.norm_natCast] at h
    rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) hp0]
    linarith
  rw [localTerm, localDensity, ite_eq_left hm, ite_eq_right hs.ne_empty, norm_mul, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, mul_one]
  refine (mul_le_mul hden (weight_bound hp hz hL hs) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [neg_add, Real.rpow_add hp0, Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]

theorem sum_norm_localTerm (hp : p.Prime) (b : ι → ℕ) (m : Option ℕ)
    {z : ι → ℂ} (hz : ∀ i, (z i).re = 1 / L) (hL : 0 < L) :
    (∑ S : Finset ι, ‖localTerm b m z p S‖) ≤
      1 + (exponent ι : ℝ) * (p : ℝ) ^ (-(1 + 1 / L)) := by
  let A := LocalFactors.admissible univ (fun i => b i % p) (excluded m p)
  have hn : ∅ ∉ A := fun h => not_nonempty_empty (LocalFactors.mem_admissible.mp h).1
  have he : (∑ S : Finset ι, ‖localTerm b m z p S‖) = ∑ S ∈ insert ∅ A, ‖localTerm b m z p S‖ := by
    symm
    refine sum_subset (subset_univ _) fun S _ hs => ?_
    have hs' : S ∉ allowed b m p := hs
    simp [localTerm, localDensity, hs']
  have h0 : localTerm b m z p ∅ = 1 := by
    have h : ∅ ∈ allowed b m p := mem_insert_self ..
    simp [localTerm, localDensity, h, LocalFactors.weight]
  rw [he, sum_insert hn, h0, norm_one]
  refine add_le_add le_rfl ((sum_le_sum (fun S hS => nonempty_term_bound hp b m hz hL hS)).trans ?_)
  have hc : (A.card : ℝ) ≤ 2 ^ Fintype.card ι := by
    exact_mod_cast (show A.card ≤ 2 ^ Fintype.card ι by
      simpa [A] using LocalFactors.admissible_card_le univ (fun i => b i % p) (excluded m p))
  rw [sum_const, nsmul_eq_mul, exponent, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, mul_comm (A.card : ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity)

private theorem zeta_factor (hp : p.Prime) {σ : ℝ} (hσ : 1 < σ) :
    1 + (p : ℝ) ^ (-σ) ≤ ‖(1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹‖ := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hu := Real.rpow_lt_one_of_one_lt_of_neg hp' (by linarith : -σ < 0)
  have he : (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.ofReal_natCast]
  rw [he, norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr hu.le), inv_eq_one_div,
    le_div_iff₀ (sub_pos.mpr hu)]
  nlinarith [sq_nonneg ((p : ℝ) ^ (-σ))]

theorem finite_zeta_bound (hP : ∀ p ∈ P, Nat.Prime p) {σ : ℝ} (hσ : 1 < σ) (D : ℕ) :
    (∏ p ∈ P, (1 + (D : ℝ) * (p : ℝ) ^ (-σ))) ≤ ‖riemannZeta (σ : ℂ)‖ ^ D := by
  let f (p : ℕ) := ‖(1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹‖
  have hb : ∏ p ∈ P, f p ≤ ‖riemannZeta (σ : ℂ)‖ := by
    have h := (riemannZeta_eulerProduct (s := (σ : ℂ)) (by simpa using hσ)).norm
    obtain ⟨N, hN⟩ := P.exists_nat_subset_range
    apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [norm_prod]
    refine prod_le_prod_of_subset_of_one_le₀ ?_ (fun _ _ => norm_nonneg _) ?_
    · exact fun p hp => Nat.mem_primesBelow.mpr ⟨lt_of_lt_of_le (mem_range.mp (hN hp)) hn, hP p hp⟩
    · exact fun p hp _ => (le_add_of_nonneg_right (by positivity)).trans
        (zeta_factor (Nat.prime_of_mem_primesBelow hp) hσ)
  refine le_trans ?_ (pow_le_pow_left₀ (prod_nonneg (fun _ _ => norm_nonneg _)) hb D)
  rw [← prod_pow]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
  exact (one_add_mul_le_pow (by linarith [show 0 ≤ (p : ℝ) ^ (-σ) by positivity]) D).trans
    (pow_le_pow_left₀ (by positivity) (zeta_factor (hP p hp) hσ) D)

theorem sum_norm_term_le_zeta (hP : ∀ p ∈ P, Nat.Prime p) (b : ι → ℕ) (m : Option ℕ)
    {z : ι → ℂ} (hz : ∀ i, (z i).re = 1 / L) (hL : 0 < L) :
    (∑ d ∈ tuples P ι, ‖term d b m z‖) ≤ ‖riemannZeta (1 + ((1 / L : ℝ) : ℂ))‖ ^ exponent ι := by
  have hi : Function.Injective (decode (P := P) (ι := ι)) :=
    Function.LeftInverse.injective (encode_decode hP)
  have hσ : (1 : ℝ) < 1 + 1 / L := lt_add_of_pos_right _ (by positivity)
  have h := finite_zeta_bound hP hσ (exponent ι)
  rw [Complex.ofReal_add, Complex.ofReal_one, prod_subtype P (fun p => Iff.rfl)] at h
  rw [tuples, sum_image hi.injOn]
  simp_rw [term_decode hP, norm_prod]
  rw [← Fintype.prod_sum (κ := fun _ : P => Finset ι) (fun p S => ‖localTerm b m z p.val S‖)]
  refine le_trans ?_ h
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
    (fun p _ => sum_norm_localTerm (hP p p.property) b m hz hL)

theorem eventually_zeta_le : ∀ᶠ L : ℝ in atTop,
    ‖riemannZeta (1 + ((1 / L : ℝ) : ℂ))‖ ≤ 2 * L := by
  obtain ⟨C, hC, ρ, hρ, hpole⟩ := exists_zetaPoleBounds
  have ht : Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop C, ht.eventually (gt_mem_nhds hρ)] with L hL hsmall
  have hpos := hC.trans_le hL
  have hn : ‖((1 / L : ℝ) : ℂ)‖ = 1 / L := Complex.norm_of_nonneg (by positivity)
  have hz : ((1 / L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 : ℝ) / L ≠ 0)
  have h := (hpole _ hz (hn.trans_lt hsmall)).1
  have hr := norm_sub_norm_le (((1 / L : ℝ) : ℂ) * riemannZeta (1 + ((1 / L : ℝ) : ℂ))) 1
  rw [norm_mul, norm_one, hn] at hr
  rw [hn] at h
  have hc : C * (1 / L) ≤ 1 := by rw [← mul_div_assoc, mul_one, div_le_one hpos]; exact hL
  rw [← div_le_iff₀ hpos]
  rw [one_div, inv_mul_eq_div] at hr
  simp only [one_div] at h hc ⊢
  linarith

/-- The same cutoff works for every finite prime set, choice of shifts, mark and frequency. -/
theorem eventually_sum_norm_term (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
      ∀ (b : ι → ℕ) (m : Option ℕ) (z : ι → ℂ), (∀ i, (z i).re = 1 / L) →
      (∑ d ∈ tuples P ι, ‖term d b m z‖) ≤ 2 ^ exponent ι * L ^ exponent ι := by
  filter_upwards [eventually_gt_atTop 0, eventually_zeta_le] with L hL hζ
  intro P hP b m z hz
  rw [← mul_pow]
  exact (sum_norm_term_le_zeta hP b m hz hL).trans (pow_le_pow_left₀ (norm_nonneg _) hζ _)

theorem eventually_euler_majorant (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∀ᶠ L : ℝ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
      ∀ (b : ι → ℕ) (m : Option ℕ) (z : ι → ℂ), (∀ i, (z i).re = 1 / L) →
      ‖∏ p : P, LocalFactors.P p.val univ (fun i => b i % p.val) (excluded m p)
        (LocalFactors.weight p.val z)‖ ≤ 2 ^ exponent ι * L ^ exponent ι := by
  filter_upwards [eventually_sum_norm_term ι] with L h
  intro P hP b m z hz
  rw [← finite_euler hP b m z]
  exact (norm_sum_le _ _).trans (h P hP b m z hz)

end PrimeGapChains.EulerExpansion
