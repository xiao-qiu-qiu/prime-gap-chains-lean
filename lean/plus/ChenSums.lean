import ChenSumsLevels
import ChenSumsResidual
import ChenProfile

open Filter Finset Real AnalyticNumberTheory.SieveMethods
noncomputable section
namespace PrimeGapChains

open ChenSums

private theorem chen_band_mass {X : ℝ} (h : (∑ p ∈ chenBand X, (p : ℝ)⁻¹) < 0.096) :
    (∑ p ∈ chenBand X, 1 / ((p : ℝ) - 1)) ≤ 1 := by
  calc
    _ ≤ ∑ p ∈ chenBand X, 2 * (p : ℝ)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast (mem_chenBand.mp hp).1.two_le
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    _ ≤ 1 := by rw [← mul_sum]; linarith

private theorem chen_band_main {X ε A V : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (h : (∑ p ∈ chenBand X, (p : ℝ)⁻¹) < 0.096)
    (hl : exp eulerMascheroniConstant * (0.1 ^ 2 * 0.9 / 2) - ε ≤
        ∑ p ∈ chenBand X,
          linearSieveLower (3.1 - log p / log (X ^ (0.16129 : ℝ))) / ((p : ℝ) - 1)) :
    A * V * (exp eulerMascheroniConstant * (0.1 ^ 2 * 0.9 / 2) - 2 * ε) ≤
      ∑ p ∈ chenBand X, A / p.totient * V *
        (linearSieveLower (3.1 - log p / log (X ^ (0.16129 : ℝ))) - ε) := by
  let F (p : ℕ) := linearSieveLower (3.1 - log p / log (X ^ (0.16129 : ℝ)))
  calc
    _ ≤ A * V * ((∑ p ∈ chenBand X, F p / ((p : ℝ) - 1)) -
        ε * ∑ p ∈ chenBand X, 1 / ((p : ℝ) - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hV)
      unfold F
      linarith only [hl, mul_le_mul_of_nonneg_left (chen_band_mass h) hε.le]
    _ = _ := by
      rw [mul_sum, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      have h := (mem_chenBand.mp hp).1
      rw [Nat.totient_prime h, Nat.cast_sub h.one_lt.le, Nat.cast_one]
      unfold F
      ring

/-- The weighted first sifted sum minus half the second. All arithmetic
remainders are paid from one absolute-error budget. -/
theorem chen_score_bound {Ω : Type*} (C : ℕ) (hC : 2 ≤ C) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, let w := (log X) ^ C
      ∀ (S : Finset Ω) (f : Ω → ℕ) (W : Ω → ℝ) (A : ℝ),
        (∀ i ∈ S, 0 ≤ W i) → 0 ≤ A → chenResidual w X S f W A ≤ η →
        (∑ i ∈ S, W i * chenScore w X (f i)) ≤
          A * siftEuler w (X ^ (0.16129 : ℝ)) *
            (exp eulerMascheroniConstant *
              (2 / 3.1 * (1 + 0.1 ^ 2 / 4 - 3 * 0.1 ^ 3 / 20) - 0.1 ^ 2 * 0.9 / 4) + η) +
          2 * η := by
  have he := half_pos hη
  obtain ⟨Y₀, hsieve⟩ := eventually_atTop.mp (chen_sifted_bounds (Ω := Ω) he)
  filter_upwards [levels C hC, eventually_gt_atTop 1, chen_band_recip_lt,
    chen_profile_lower _ he, (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.16129)).eventually
      (eventually_ge_atTop Y₀)] with X hw hX hrec hlow hcut
  intro w S f W A hW hA herr
  let Y := X ^ (0.16129 : ℝ)
  let D := X ^ (0.499999 : ℝ)
  let P := siftModulus w Y
  let V := siftEuler w Y
  have hY : 2 ≤ Y := hw.1.trans hw.2.1.le
  have hYD : Y ≤ D := Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num)
  have hDX : D ≤ X := Real.rpow_le_self_of_one_le hX.le (by norm_num)
  have hV : 0 ≤ V := (siftEuler_pos hw.1 _).le
  have hfirst : (∑ i ∈ S with (f i).Coprime P, W i) ≤
      A * V * (linearSieveUpper 3.1 + η / 2) + η := by
    have hu := (hsieve D (hcut.trans hYD) w Y 3.1 hw.1 (hw.2.2 _ hYD hDX)
      hY (by norm_num) (level_first hX).le S f W A hW hA).2
    exact hu.trans (add_le_add le_rfl ((error_first w hX S f W A).trans herr))
  have hsecond :
      A * V * (exp eulerMascheroniConstant * (0.1 ^ 2 * 0.9 / 2) - 2 * (η / 2)) - η ≤
        ∑ p ∈ chenBand X, ∑ i ∈ S.filter (fun i => p ∣ f i) with (f i).Coprime P, W i := by
    refine (sub_le_sub (chen_band_main he hA hV hrec hlow)
      ((error_second hX hw.2.1 S f W A).trans herr)).trans ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hu, hlevel⟩ := level_second hX hp
    have hpy : Y ≤ D / p :=
      (Real.self_le_rpow_of_one_le (by linarith : 1 ≤ Y) hu).trans hlevel.le
    have hpx : D / p ≤ X := (div_le_self (by unfold D; positivity)
      (by exact_mod_cast (mem_chenBand.mp hp).1.one_lt.le)).trans hDX
    exact (hsieve (D / p) (hcut.trans hpy) w Y (3.1 - log p / log Y)
      hw.1 (hw.2.2 _ hpy hpx) hY hu hlevel.le _ f W (A / p.totient)
      (fun i hi => hW i (mem_filter.mp hi).1) (by positivity)).1
  rw [score_sum]
  change (∑ i ∈ S with (f i).Coprime P, W i) -
      (∑ p ∈ chenBand X, ∑ i ∈ S.filter (fun i => p ∣ f i) with (f i).Coprime P, W i) / 2 ≤
    A * V * _ + 2 * η
  refine (sub_le_sub hfirst (div_le_div_of_nonneg_right hsecond
    (by norm_num : (0 : ℝ) ≤ 2))).trans ?_
  have hu := mul_le_mul_of_nonneg_left chen_profile_upper (mul_nonneg hA hV)
  linear_combination hu + hη.le / 2

end PrimeGapChains
