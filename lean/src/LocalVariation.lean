import LocalFactors

/-! Uniform perturbation estimates for local factors, including collision primes. -/

noncomputable section
namespace PrimeGapChains.LocalFactors

open Finset Real

variable {ι α β : Type*} [DecidableEq ι] [DecidableEq α] [DecidableEq β]

private theorem product_variation (s : Finset ι) (f g : ι → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 2) (hg : ∀ i ∈ s, ‖g i‖ ≤ 2)
    (hfg : ∀ i ∈ s, ‖f i - g i‖ ≤ t) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ s.card * 2 ^ s.card * t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : s ⊆ insert i s := subset_insert _ _
    have hprod : ‖∏ j ∈ s, g j‖ ≤ 2 ^ s.card := by
      refine (Finset.norm_prod_le s g).trans ?_
      simpa using prod_le_prod₀ (fun j _ => norm_nonneg (g j)) (fun j hj => hg j (hs hj))
    have hstep := ih (fun j hj => hf j (hs hj)) (fun j hj => hg j (hs hj))
      (fun j hj => hfg j (hs hj))
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      pow_succ, show ∀ x y : ℂ, f i * x - g i * y = f i * (x - y) + (f i - g i) * y by
        intros; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul (hf i (mem_insert_self ..)) hstep (norm_nonneg _) (by norm_num))
      (mul_le_mul (hfg i (mem_insert_self ..)) hprod (norm_nonneg _) ht)).trans ?_
    linarith only [show 0 ≤ 2 ^ s.card * t by positivity]

private theorem single_bound {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    1 - u ≠ 0 ∧ ‖1 - u‖ ≤ 2 ∧ ‖(1 - u)⁻¹‖ ≤ 2 := by
  have hlo := norm_sub_norm_le (1 : ℂ) u
  have hhi := norm_sub_le (1 : ℂ) u
  rw [norm_one] at hlo hhi
  have hpos : 0 < ‖1 - u‖ := by linarith
  refine ⟨norm_pos_iff.mp hpos, by linarith, ?_⟩
  rw [norm_inv, inv_eq_one_div, div_le_iff₀ hpos]
  linarith

private theorem single_variation {u v : ℂ} (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2)
    (n : ℕ) :
    ‖(1 - u) ^ ((-1 : ℤ) ^ n)‖ ≤ 2 ∧
    ‖(1 - u) ^ ((-1 : ℤ) ^ n) - (1 - v) ^ ((-1 : ℤ) ^ n)‖ ≤ 4 * ‖u - v‖ := by
  obtain ⟨hu₀, hu₁, hu₂⟩ := single_bound hu
  obtain ⟨hv₀, _, hv₂⟩ := single_bound hv
  rcases neg_one_pow_eq_or ℤ n with h | h
  · rw [h, zpow_one, zpow_one, sub_sub_sub_cancel_left, norm_sub_rev v u]
    exact ⟨hu₁, by linarith [norm_nonneg (u - v)]⟩
  · simp only [h, zpow_neg, zpow_one]
    refine ⟨hu₂, ?_⟩
    rw [show (1 - u)⁻¹ - (1 - v)⁻¹ = (1 - u)⁻¹ * (1 - v)⁻¹ * (u - v) by field_simp; ring,
      norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul hu₂ hv₂ (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)) (norm_nonneg _)

variable {p : ℕ} {Γ : Finset ι} {b : ι → α} {r : ι → β} {D : Finset β}
  {w v : Finset ι → ℂ} {t : ℝ}

private theorem P_variation (hp : 2 ≤ p) (hd : D.card ≤ 1) (ht : 0 ≤ t)
    (hdiff : ∀ S ⊆ Γ, ‖w S - v S‖ ≤ t) :
    ‖P p Γ r D w - P p Γ r D v‖ ≤ 2 * 2 ^ Γ.card * t / (p : ℝ) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hd' : (D.card : ℝ) ≤ 1 := by exact_mod_cast hd
  have hc : ((admissible Γ r D).card : ℝ) ≤ 2 ^ Γ.card := by
    exact_mod_cast admissible_card_le Γ r D
  rw [P, P, add_sub_add_left_eq_sub, ← sub_div, ← sum_sub_distrib, norm_div,
    ← Complex.ofReal_natCast, ← Complex.ofReal_natCast D.card, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg (by linarith : (0 : ℝ) ≤ p - D.card)]
  have hs : ‖∑ S ∈ admissible Γ r D, ((-1 : ℂ) ^ S.card * w S - (-1 : ℂ) ^ S.card * v S)‖ ≤
      2 ^ Γ.card * t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc ht)
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro S hS
    rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hdiff S (mem_admissible.mp hS).2.1
  refine (div_le_div_of_nonneg_right hs (by linarith)).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left (show (p : ℝ) ≤ 2 * (p - (D.card : ℝ)) by linarith)
    (show 0 ≤ 2 ^ Γ.card * t by positivity)]

private theorem B_inv_bound (hp : 2 ≤ p) (hw : ∀ S ⊆ Γ, ‖w S‖ ≤ 1)
    (hv : ∀ S ⊆ Γ, ‖v S‖ ≤ 1) (ht : 0 ≤ t) (hdiff : ∀ S ⊆ Γ, ‖w S - v S‖ ≤ t) :
    ‖(B p Γ b w)⁻¹‖ ≤ 2 ^ (2 ^ Γ.card : ℕ) ∧
    ‖(B p Γ b w)⁻¹ - (B p Γ b v)⁻¹‖ ≤
      (2 : ℝ) ^ Γ.card * 2 ^ (2 ^ Γ.card : ℕ) * (4 * (t / p)) := by
  let A := admissible Γ b ∅
  let F := fun (u : Finset ι → ℂ) S => (1 - u S / p) ^ ((-1 : ℤ) ^ S.card)
  have he (u : Finset ι → ℂ) : (B p Γ b u)⁻¹ = ∏ S ∈ A, F u S := by
    simp only [B, F, A, zpow_neg, prod_inv_distrib, inv_inv]
  have hu {u : Finset ι → ℂ} (h : ∀ S ⊆ Γ, ‖u S‖ ≤ 1) (S) (hS : S ∈ A) :
      ‖u S / (p : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right (h S (mem_admissible.mp hS).2.1) (Nat.cast_nonneg _)).trans
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp))
  have hF {u : Finset ι → ℂ} (h : ∀ S ⊆ Γ, ‖u S‖ ≤ 1) (S) (hS : S ∈ A) :
      ‖F u S‖ ≤ 2 := (single_variation (hu h S hS) (hu h S hS) S.card).1
  have hdiff' (S) (hS : S ∈ A) : ‖F w S - F v S‖ ≤ 4 * (t / p) := by
    refine (single_variation (hu hw S hS) (hu hv S hS) S.card).2.trans ?_
    rw [← sub_div, norm_div, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (hdiff S (mem_admissible.mp hS).2.1) (Nat.cast_nonneg _)) (by norm_num)
  have hc : A.card ≤ 2 ^ Γ.card := admissible_card_le Γ b ∅
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc
  rw [he, he]
  constructor
  · refine (Finset.norm_prod_le _ _).trans (le_trans ?_ hpow)
    simpa using prod_le_prod₀ (fun S _ => norm_nonneg (F w S)) (hF hw)
  · refine (product_variation A (F w) (F v) (by positivity : 0 ≤ 4 * (t / p))
      (hF hw) (hF hv) hdiff').trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hc) hpow (by positivity)
      (by positivity)) (by positivity)

def variationConstant (M : ℕ) : ℝ :=
  2 * 2 ^ M * 2 ^ (2 ^ M : ℕ) + (1 + 2 ^ M) * (2 ^ M * 2 ^ (2 ^ M : ℕ)) * 4

theorem variationConstant_pos (M : ℕ) : 0 < variationConstant M := by
  unfold variationConstant
  positivity

/-- Both the reduced residue map `r` and the original label map `b` are
arbitrary. In particular a zero of `P` causes no loss in this estimate. -/
theorem quotient_variation (b : ι → α) (r : ι → β) (hp : 2 ≤ p) (hd : D.card ≤ 1)
    (hw : ∀ S ⊆ Γ, ‖w S‖ ≤ 1) (hv : ∀ S ⊆ Γ, ‖v S‖ ≤ 1)
    (ht : 0 ≤ t) (hdiff : ∀ S ⊆ Γ, ‖w S - v S‖ ≤ t) :
    ‖P p Γ r D w / B p Γ b w - P p Γ r D v / B p Γ b v‖ ≤
      variationConstant Γ.card * t / p := by
  have hP := P_variation (r := r) hp hd ht hdiff
  obtain ⟨hB, hdiffB⟩ := B_inv_bound (b := b) hp hw hv ht hdiff
  have hvP : ‖P p Γ r D v‖ ≤ 1 + 2 ^ Γ.card := by
    have h := P_variation (v := fun _ => 0) (w := v) (r := r) (Γ := Γ) hp hd zero_le_one
      (by simpa using hv)
    have h₀ : P p Γ r D (fun _ => 0) = 1 := by simp [P]
    rw [h₀, mul_one] at h
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have h' : 2 * (2 : ℝ) ^ Γ.card / p ≤ 2 ^ Γ.card := by
      rw [div_le_iff₀ (by linarith)]
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hp' (by positivity))
    have hn := norm_sub_norm_le (P p Γ r D v) 1
    rw [norm_one] at hn
    linarith only [hn, h, h']
  rw [div_eq_mul_inv, div_eq_mul_inv,
    show ∀ x y a b : ℂ, x * a - y * b = (x - y) * a + y * (a - b) by intros; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul hP hB (norm_nonneg _) (by positivity))
    (mul_le_mul hvP hdiffB (norm_nonneg _) (by positivity))).trans_eq ?_
  unfold variationConstant
  ring

theorem quotient_norm (b : ι → α) (r : ι → β) (hp : 2 ≤ p) (hd : D.card ≤ 1)
    (hw : ∀ S ⊆ Γ, ‖w S‖ ≤ 1) :
    ‖P p Γ r D w / B p Γ b w‖ ≤ 1 + variationConstant Γ.card / p := by
  have h := quotient_variation b r hp hd hw (v := fun _ => 0) (by simp) zero_le_one
    (by simpa using hw)
  have h₀ : P p Γ r D (fun _ => 0) / B p Γ b (fun _ => 0) = 1 := by simp [P, B]
  rw [h₀, mul_one] at h
  have hn := norm_sub_norm_le (P p Γ r D w / B p Γ b w) 1
  rw [norm_one] at hn
  linarith only [hn, h]

theorem quotient_norm_cpow (b : ι → α) (r : ι → β) (hp : 2 ≤ p) (hd : D.card ≤ 1)
    {z : ι → ℂ} (hz : ∀ i ∈ Γ, 0 ≤ (z i).re) :
    ‖P p Γ r D (weight p z) / B p Γ b (weight p z)‖ ≤ 1 + variationConstant Γ.card / p :=
  quotient_norm b r hp hd fun _ hS => weight_norm_le hp hz hS

omit [DecidableEq ι] in
theorem weight_sub_one (hp : 2 ≤ p) {z : ι → ℂ} (hz : ∀ i ∈ Γ, 0 ≤ (z i).re)
    (ht : 0 ≤ t) (hz' : ∀ i ∈ Γ, ‖z i‖ ≤ t) {S : Finset ι} (hs : S ⊆ Γ) :
    ‖weight p z S - 1‖ ≤ 2 * log p * (Γ.card * t) := by
  let x := Complex.log (p : ℂ) * (-(∑ i ∈ S, z i))
  have he : weight p z S = Complex.exp x :=
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (show p ≠ 0 by omega)) _
  have hlog := log_nonneg (by exact_mod_cast (show 1 ≤ p by omega) : (1 : ℝ) ≤ p)
  have hx : ‖x‖ ≤ log p * (Γ.card * t) := by
    unfold x
    rw [norm_mul, norm_neg, ← Complex.natCast_log, Complex.norm_of_nonneg hlog]
    apply mul_le_mul_of_nonneg_left _ hlog
    refine (norm_sum_le_of_le S (fun i hi => hz' i (hs hi))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) ht
  rcases le_total ‖x‖ 1 with hh | hh
  · rw [he]
    exact (Complex.norm_exp_sub_one_le hh).trans (by linarith only [hx])
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith only [hx, hh, weight_norm_le hp hz hs]

theorem quotient_variation_cpow (b : ι → α) (r : ι → β) (hp : 2 ≤ p) (hd : D.card ≤ 1)
    {z : ι → ℂ} (hz : ∀ i ∈ Γ, 0 ≤ (z i).re) (ht : 0 ≤ t) (hz' : ∀ i ∈ Γ, ‖z i‖ ≤ t) :
    ‖P p Γ r D (weight p z) / B p Γ b (weight p z) -
      P p Γ r D (fun _ => 1) / B p Γ b (fun _ => 1)‖ ≤
      variationConstant Γ.card * (2 * log p * (Γ.card * t)) / p := by
  have hlog := log_nonneg (by exact_mod_cast (show 1 ≤ p by omega) : (1 : ℝ) ≤ p)
  exact quotient_variation b r hp hd (fun _ hS => weight_norm_le hp hz hS) (by simp)
    (by positivity) (fun _ hS => weight_sub_one hp hz ht hz' hS)

def frequency (L : ℝ) (u : ι → ℝ) (i : ι) : ℂ := (1 + Complex.I * u i) / L

omit [DecidableEq ι] in
theorem frequency_bounds {L : ℝ} (hL : 1 ≤ L) {u : ι → ℝ} {i : ι} (hu : |u i| ≤ √L) :
    0 ≤ (frequency L u i).re ∧ ‖frequency L u i‖ ≤ 2 / √L := by
  have hL' : 0 < L := by linarith
  have hs : 1 ≤ √L := by simpa using sqrt_le_sqrt hL
  unfold frequency
  constructor
  · simp [Complex.div_ofReal_re, hL'.le]
  · rw [norm_div, Complex.norm_of_nonneg hL'.le]
    refine (div_le_div_of_nonneg_right (norm_add_le _ _) hL'.le).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, norm_one, Complex.norm_real, Real.norm_eq_abs]
    rw [div_le_div_iff₀ hL' (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (show 1 + |u i| ≤ 2 * √L by linarith)
      (sqrt_nonneg L), sq_sqrt hL'.le]

theorem quotient_variation_frequency (b : ι → α) (r : ι → β) (hp : 2 ≤ p) (hd : D.card ≤ 1)
    {L : ℝ} (hL : 1 ≤ L) {u : ι → ℝ} (hu : ∀ i ∈ Γ, |u i| ≤ √L) :
    ‖P p Γ r D (weight p (frequency L u)) / B p Γ b (weight p (frequency L u)) -
      P p Γ r D (fun _ => 1) / B p Γ b (fun _ => 1)‖ ≤
      (4 * Γ.card * variationConstant Γ.card) * log p / (√L * p) := by
  refine (quotient_variation_cpow b r hp hd (z := frequency L u)
    (fun i hi => (frequency_bounds hL (hu i hi)).1) (by positivity : 0 ≤ 2 / √L)
    (fun i hi => (frequency_bounds hL (hu i hi)).2)).trans_eq ?_
  ring

end PrimeGapChains.LocalFactors
