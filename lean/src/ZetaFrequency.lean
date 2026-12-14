import ZetaProduct
import FourierKernel

/-! Uniform extraction of the zeta factors on the retained Fourier frequencies. -/

open Finset Filter Real
noncomputable section

namespace PrimeGapChains

open LocalFactors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def poleKernel (b : ι → ℕ) (u : Frequency ι) : ℂ :=
  ∏ S ∈ admissible univ b ∅, (∑ i ∈ S, freqWeight u i) ^ (-((-1 : ℤ) ^ S.card))

omit [Fintype ι] [DecidableEq ι] in
theorem freqWeight_sum_lower (u : Frequency ι) {S : Finset ι} (hS : S.Nonempty) :
    1 ≤ ‖∑ i ∈ S, freqWeight u i‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  simp only [Complex.re_sum, freqWeight, Complex.sub_re, Complex.one_re,
    Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_pos.mpr hS

omit [Fintype ι] [DecidableEq ι] in
private theorem freqWeight_bound (u : Frequency ι) (i : ι) :
    ‖freqWeight u i‖ ≤ 1 + |2 * π * u i| := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem continuous_poleKernel (b : ι → ℕ) : Continuous (poleKernel b) := by
  unfold poleKernel
  refine continuous_finsetProd _ fun S hS => ?_
  have hcont : Continuous (fun u : Frequency ι => ∑ i ∈ S, freqWeight u i) := by
    refine continuous_finsetSum _ fun i _ => ?_
    unfold freqWeight
    fun_prop
  exact hcont.zpow₀ _ fun u => Or.inl (norm_pos_iff.mp
    (zero_lt_one.trans_le (freqWeight_sum_lower u (mem_admissible.mp hS).1)))

theorem norm_poleKernel_le (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∀ (b : ι → ℕ) (u : Frequency ι),
      ‖poleKernel b u‖ ≤ C * (1 + ‖u‖) ^ D := by
  let A : ℝ := 1 + Fintype.card ι * (1 + 2 * π)
  let D := Fintype.card (Finset ι)
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  refine ⟨A ^ D, pow_pos (zero_lt_one.trans_le hA) _, D, ?_⟩
  intro b u
  have hbase : 1 ≤ A * (1 + ‖u‖) := one_le_mul_of_one_le_of_one_le hA
    (le_add_of_nonneg_right (norm_nonneg _))
  rw [← mul_pow]
  refine (Finset.norm_prod_le _ _).trans (le_trans ?_
    (pow_le_pow_right₀ hbase (card_le_univ (admissible univ b ∅))))
  rw [← prod_const]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro S hS
  rcases neg_one_pow_eq_or ℤ S.card with he | he
  · rw [he, zpow_neg, zpow_one, norm_inv]
    exact (inv_le_one_of_one_le₀ (freqWeight_sum_lower u (mem_admissible.mp hS).1)).trans hbase
  rw [he, neg_neg, zpow_one]
  have hb (i : ι) : ‖freqWeight u i‖ ≤ (1 + 2 * π) * (1 + ‖u‖) := by
    refine (freqWeight_bound u i).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    have hu : |u i| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
    linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * π), norm_nonneg u, pi_pos]
  refine (norm_sum_le_of_le S (fun i _ => hb i)).trans ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ S))
    (by positivity : 0 ≤ 1 + 2 * π)).trans (le_add_of_nonneg_left zero_le_one)

omit [DecidableEq ι] in
theorem scaled_freqWeight_sum_bound {L : ℝ} (hL : 1 ≤ L) {u : Frequency ι}
    (hu : ∀ i, |2 * π * u i| ≤ √L) (S : Finset ι) :
    ‖(∑ i ∈ S, freqWeight u i) / (L : ℂ)‖ ≤ 2 * Fintype.card ι / √L := by
  have hL' : 0 < L := by linarith
  have hs : 1 ≤ √L := by simpa using sqrt_le_sqrt hL
  have hi (i : ι) : ‖freqWeight u i‖ ≤ 2 * √L :=
    (freqWeight_bound u i).trans (by linarith [hu i])
  rw [norm_div, Complex.norm_of_nonneg hL'.le]
  refine (div_le_div_of_nonneg_right (norm_sum_le_of_le S (fun i _ => hi i)) hL'.le).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_univ S)) (by positivity : 0 ≤ 2 * √L)) hL'.le).trans_eq ?_
  rw [div_eq_div_iff hL'.ne' (by positivity)]
  linear_combination 2 * (Fintype.card ι : ℝ) * Real.sq_sqrt hL'.le

/-- Uniform over the labels, including all changes of the equal-shift pattern. -/
theorem eventually_B_frequency (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ (b : ι → ℕ) (u : Frequency ι),
      (∀ i, |2 * π * u i| ≤ √L) →
      ∃ E : ℂ, ‖E‖ ≤ C / √L ∧
        HasProd (fun p : Nat.Primes =>
          B p.val univ b (weight p.val (fun i => freqWeight u i / L)))
          ((L : ℂ) ^ (-((univ.image b).card : ℤ)) * (1 + E) * poleKernel b u) := by
  obtain ⟨C, hC, ρ, hρ, hz⟩ := exists_zetaPoleBounds
  let A : ℝ := 2 * Fintype.card ι
  let D : ℝ := C * Fintype.card (Finset ι) * A
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨2 * D + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_sqrt_atTop.eventually (eventually_gt_atTop (A / ρ)),
    tendsto_sqrt_atTop.eventually (eventually_ge_atTop (2 * D))] with L hL hr hd
  intro b u hu
  have hL' : 0 < L := by linarith
  have hs : 0 < √L := by positivity
  have hsmall : A / √L < ρ := by
    rw [div_lt_iff₀ hs, mul_comm]
    exact (div_lt_iff₀ hρ).mp hr
  have hsum : C * ∑ S ∈ admissible univ b ∅, ‖(∑ i ∈ S, freqWeight u i) / (L : ℂ)‖ ≤
      D / √L := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (sum_le_sum (s := admissible univ b ∅) (fun S _ => scaled_freqWeight_sum_bound hL hu S)) hC.le)
    rw [sum_const, nsmul_eq_mul]
    change C * (((admissible univ b ∅).card : ℝ) * (A / √L)) ≤ _
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) hC.le) hA) hs.le
  have hw (i : ι) (_hi : i ∈ (univ : Finset ι)) : 0 < (freqWeight u i / L).re := by
    simp [freqWeight, Complex.div_ofReal_re, hL']
  obtain ⟨E, hE, hp⟩ := B_extract hz hC univ b (freqWeight u) (L := L) (by exact_mod_cast hL'.ne')
    hw (fun S _ => (scaled_freqWeight_sum_bound hL hu S).trans_lt hsmall)
    (hsum.trans ((div_le_iff₀ hs).mpr (by linarith)))
  refine ⟨E, hE.trans ?_, hp⟩
  refine (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs.le

end PrimeGapChains

end
