import DensityAsymptotic
import GroupProduct
import PatternAverage

open Filter Finset MeasureTheory Real
open scoped Classical ContDiff Topology
noncomputable section
namespace PrimeGapChains

def primeMark (m : Option ℕ) (n : ℕ) : ℝ :=
  match m with
  | none => 1
  | some a => if (n+a).Prime then 1 else 0

variable {ι : Type*} [Fintype ι]

def mixedAverage (X : ℝ) (F : (ι → ℝ) → ℝ) (b : ι → ℕ) (m : Option ℕ) : ℝ :=
  (1/X) * ∑ n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, primeMark m n * divisorSum X F b n

private theorem scaled_reduction {H s M : ℝ} (hH : 0 ≤ H) (hs : 0 < s) (hs' : s < 1)
    (hM : 0 < M) {F : (ι → ℝ) → ℝ} (hf : simplexSupport s F) (hF : ∀ x, |F x| ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (b : ι → ℕ) (m : Option ℕ),
      (∀ a ∈ m, s < 1/2) → (∀ a ∈ m, (a : ℝ) ≤ H * log X) →
      |log X ^ (univ.image b).card * (log X ^ m.toFinset.card * mixedAverage X F b m) -
        log X ^ (univ.image b).card * markScale X m * arithmeticDensity X s F b m| < ε := by
  let N := Fintype.card ι
  have decay {C : ℝ} (hC : 0 < C) :
      ∀ᶠ X : ℝ in atTop, ∀ (b : ι → ℕ) (u v : ℝ),
        |u - v| ≤ C / log X ^ (N+1) →
        |log X ^ (univ.image b).card * u - log X ^ (univ.image b).card * v| < ε := by
    filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop (C/ε)),
      tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hx hl
    intro b u v h
    have hl₀ := zero_lt_one.trans_le hl
    have hn : (univ.image b).card ≤ N := card_image_le.trans (card_le_univ _)
    rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hl₀.le _)]
    apply lt_of_le_of_lt (mul_le_mul (pow_le_pow_right₀ hl hn) h (abs_nonneg _) (by positivity))
    rw [pow_succ, show log X ^ N * (C / (log X ^ N * log X)) = C / log X by field_simp]
    exact (div_lt_iff₀ hl₀).mpr (by linarith [(div_lt_iff₀ hε).mp hx])
  obtain ⟨C,hC,h⟩ := plain_reduction (ι := ι) (N+1) hs' hM
  have hm : ∀ᶠ X : ℝ in atTop, ∀ (b : ι → ℕ) (a : ℕ), s < 1/2 →
      (a : ℝ) ≤ H * log X →
      |log X ^ (univ.image b).card * (log X * mixedAverage X F b (some a)) -
        log X ^ (univ.image b).card * (mainTerm X * markedDensitySum X s F b a)| < ε := by
    by_cases hs₂ : s < 1/2
    · obtain ⟨D,hD,hd⟩ := marked_reduction (ι := ι) (N+1) hs hs₂ hH hM
      filter_upwards [hd, decay hD] with X hd' hdec
      intro b a _ ha
      apply hdec
      simpa [mixedAverage, primeMark, sum_filter, div_eq_mul_inv, ← mul_assoc] using
        hd' F b a ha hf hF
    · exact Eventually.of_forall fun _ _ _ hlt => (hs₂ hlt).elim
  filter_upwards [h,decay hC,hm] with X hx hd hm'
  intro b m hs₂ ha
  cases m with
  | none =>
    simpa [arithmeticDensity, markScale, mixedAverage, primeMark] using
      hd b _ _ (hx F b hf hF)
  | some a =>
    simpa [arithmeticDensity, markScale, mul_assoc] using
      hm' b a (hs₂ a rfl) (ha a rfl)

variable [DecidableEq ι]

/-- Uniform mixed moment for the actual Möbius divisor sum. The mark here is
an indicator, so the exponent counts all distinct shifts including the mark. -/
theorem mixed_moment {H s : ℝ} (hH : 0 ≤ H) (hs : s < 1)
    {F : (ι → ℝ) → ℝ} (hf : simplexSupport s F) (hc : HasCompactSupport F)
    (hd : ContDiff ℝ ∞ F) (Φ : SchwartzMap (Frequency ι) ℂ)
    (hΦ : ∀ x, (F x : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (b : ι → ℕ) (m : Option ℕ),
      (∀ a ∈ m, s < 1/2) → (∀ i, (b i : ℝ) ≤ H * log X) →
      (∀ a ∈ m, (a : ℝ) ≤ H * log X) →
      ∀ {r : ℕ} (a : Fin r → ℕ), EnumeratesShifts a b m →
      |log X ^ r * mixedAverage X F b m - singularSeries a * poleConstant Φ b| < ε := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hd.continuous
  have hF : ∀ x, |F x| ≤ max 1 M := fun x => (hM x).trans (le_max_right _ _)
  have hsup : simplexSupport (max s (1/4)) F :=
    fun x hx hfx => (hf x hx hfx).trans (le_max_left _ _)
  have har := scaled_reduction hH (by positivity) (max_lt hs (by norm_num))
    (by positivity) hsup hF (half_pos hε)
  filter_upwards [har, density_asymptotic H hsup Φ hΦ (half_pos hε)] with X ha he
  intro b m hmark hb hm r a hen
  have ha' := ha b m (fun y hy => max_lt (hmark y hy) (by norm_num)) hm
  rw [congrArg (fun j : ℕ => log X ^ j) hen.card, pow_add, mul_assoc]
  exact (abs_sub_le _ _ _).trans_lt
    ((add_lt_add ha' (he b m hb hm a hen)).trans_eq (add_halves ε))

end PrimeGapChains
