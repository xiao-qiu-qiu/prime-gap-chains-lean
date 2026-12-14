import ChenProfileBand
import ChenProfilePoint

open Finset Filter Real MeasureTheory AnalyticNumberTheory.PrimeDistribution
open AnalyticNumberTheory.SieveMethods
open scoped Topology
noncomputable section
namespace PrimeGapChains

private def chenStep (Y : ℝ) (p : ℕ) : ℝ → ℝ :=
  Set.indicator {v | v ≤ 1.1 - log p / log Y} (fun _ => log p / p)

private theorem chenStep_integrable (Y : ℝ) (p : ℕ) :
    IntervalIntegrable (chenStep Y p) volume 0 0.1 := by
  rw [intervalIntegrable_iff]
  exact (intervalIntegrable_const (c := log p / (p : ℝ))).def'.indicator measurableSet_Iic

/-- Mertens' first theorem applied to Y < p ≤ Y^(1.1-v).
For v strictly positive the upper endpoint is strictly below Z. -/
private theorem chenStep_sum {X v : ℝ} (hX : 1 < X) (hv : v ∈ Set.Ioo (0 : ℝ) 0.1) :
    (0.1 - v) * log (X ^ (0.16129 : ℝ)) - 2 * mertensOneBound ≤
      ∑ p ∈ chenBand X, chenStep (X ^ (0.16129 : ℝ)) p v := by
  let Y := X ^ (0.16129 : ℝ)
  let U := Y ^ (1.1 - v)
  have hY : 1 < Y := one_lt_rpow hX (by norm_num)
  have hYU : Y ≤ U := by
    simpa [U] using rpow_le_rpow_of_exponent_le hY.le (show (1 : ℝ) ≤ 1.1 - v by linarith [hv.2])
  have hUZ : U < X ^ (0.177419 : ℝ) := by
    unfold U Y
    rw [← rpow_mul (zero_lt_one.trans hX).le]
    exact rpow_lt_rpow_of_exponent_lt hX (by linarith [hv.1])
  have hU := hY.trans_le hYU
  have hlog : log U = (1.1 - v) * log Y := log_rpow (zero_lt_one.trans hY) _
  let A := Nat.primesLE ⌊Y⌋₊
  let B := Nat.primesLE ⌊U⌋₊
  have hAB : A ⊆ B := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hYU),hp.2⟩
  have hmem {p : ℕ} (hp : p ∈ B \ A) : p ∈ chenBand X ∧ chenStep Y p v = log p / p := by
    obtain ⟨hp,hnot⟩ := Finset.mem_sdiff.mp hp
    rw [Nat.mem_primesLE] at hp hnot
    have hl : Y < p := lt_of_not_ge fun h => hnot ⟨Nat.le_floor h,hp.2⟩
    have hu := (Nat.le_floor_iff (zero_lt_one.trans hU).le).mp hp.1
    refine ⟨mem_chenBand.mpr ⟨hp.2,hl.le,hu.trans_lt hUZ⟩, Set.indicator_of_mem ?_ _⟩
    change v ≤ 1.1 - log p / log Y
    rw [le_sub_comm,div_le_iff₀ (log_pos hY),← hlog]
    exact log_le_log (Nat.cast_pos.mpr hp.2.pos) hu
  calc
    _ ≤ ∑ p ∈ B \ A, log p / p := by
      have hsum := sum_sdiff (f := fun p : ℕ => log p / p) hAB
      have ha := (abs_le.mp (abs_mertens_one_sub_log_le hY.le)).2
      have hb := (abs_le.mp (abs_mertens_one_sub_log_le hU.le)).1
      change (0.1 - v) * log Y - _ ≤ _
      unfold A B at hsum ⊢
      linarith only [hsum,hlog,ha,hb]
    _ = ∑ p ∈ B \ A, chenStep Y p v :=
      sum_congr rfl fun _ hp => (hmem hp).2.symm
    _ ≤ ∑ p ∈ chenBand X, chenStep Y p v := by
      apply sum_le_sum_of_subset_of_nonneg (fun _ hp => (hmem hp).1)
      intro p hp _
      have h := (mem_chenBand.mp hp).1
      exact Set.indicator_nonneg (fun _ _ => div_nonneg
        (log_nonneg (by exact_mod_cast h.one_le)) (Nat.cast_nonneg p)) _

private theorem chen_triangle {X : ℝ} (hX : 1 < X) :
    0.1 ^ 2 / 2 * log (X ^ (0.16129 : ℝ)) - 0.2 * mertensOneBound ≤
      ∑ p ∈ chenBand X, (1.1 - log p / log (X ^ (0.16129 : ℝ))) * (log p / p) := by
  let Y := X ^ (0.16129 : ℝ)
  have hi (p : ℕ) (_ : p ∈ chenBand X) := chenStep_integrable Y p
  have hs : IntervalIntegrable (fun v => ∑ p ∈ chenBand X, chenStep Y p v) volume 0 0.1 := by
    simp_rw [← Finset.sum_apply]
    exact IntervalIntegrable.sum _ hi
  have h1 : IntervalIntegrable (fun v : ℝ => 0.1 - v) volume 0 0.1 :=
    intervalIntegrable_const.sub (continuous_id.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_mono_on_of_le_Ioo
    (by norm_num : (0 : ℝ) ≤ 0.1)
    ((h1.mul_const (log Y)).sub (intervalIntegrable_const (c := 2 * mertensOneBound)))
    hs (fun _ hv => chenStep_sum hX hv)
  rw [intervalIntegral.integral_finsetSum hi,
    intervalIntegral.integral_sub (h1.mul_const (log Y)) intervalIntegrable_const,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun v : ℝ => v) from continuous_id).intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul] at h2
  have he (p : ℕ) (hp : p ∈ chenBand X) :
      (∫ v in (0 : ℝ)..0.1, chenStep Y p v) =
        (1.1 - log p / log Y) * (log p / p) := by
    have h := chen_band_log hX hp
    have ha : (1.1 - log p / log Y) ∈ Set.Icc (0 : ℝ) 0.1 := by
      unfold Y
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [chenStep, intervalIntegral.integral_indicator ha, intervalIntegral.integral_const,
      sub_zero,smul_eq_mul]
  rw [sum_congr rfl he] at h2
  unfold Y at h2
  linarith only [h2]

private theorem chen_prime_lower {X : ℝ} (hX : 1 < X) {p : ℕ} (hp : p ∈ chenBand X) :
    let Y := X ^ (0.16129 : ℝ)
    exp eulerMascheroniConstant * 0.9 *
        ((1.1 - log p / log Y) * (log p / p)) / log Y ≤
      linearSieveLower (3.1 - log p / log Y) / ((p : ℝ) - 1) := by
  intro Y
  have hY : 1 < Y := one_lt_rpow hX (by norm_num)
  have hp' : (1 : ℝ) < p := by exact_mod_cast (mem_chenBand.mp hp).1.one_lt
  have h := chen_band_log hX hp
  let u := 1.1 - log p / log Y
  have hu : u ∈ Set.Icc (0 : ℝ) 0.1 := by
    unfold u Y
    exact ⟨by linarith [h.2],by linarith [h.1]⟩
  have he : 3.1 - log p / log Y = 2 + u := by unfold u; ring
  rw [he]
  calc
    _ = exp eulerMascheroniConstant * 0.9 * (1.1 - u) * u / p := by unfold u; ring
    _ ≤ linearSieveLower (2 + u) / p :=
      div_le_div_of_nonneg_right (chen_lower_point hu) (Nat.cast_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left
      (linearSieveFunction_nonneg false (by linarith [hu.1])) (by linarith) (by linarith)

theorem chen_profile_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      exp eulerMascheroniConstant * (0.1 ^ 2 * 0.9 / 2) - ε ≤
        ∑ p ∈ chenBand X,
          linearSieveLower (3.1 - log p / log (X ^ (0.16129 : ℝ))) / ((p : ℝ) - 1) := by
  let E := exp eulerMascheroniConstant * 0.9
  have hE : 0 < E := by unfold E; positivity
  have ht : Tendsto (fun X : ℝ =>
      E * (0.2 * mertensOneBound) / log (X ^ (0.16129 : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp (tendsto_rpow_atTop (by norm_num)))
  filter_upwards [eventually_gt_atTop 1,ht.eventually (gt_mem_nhds hε)] with X hX h
  refine le_trans ?_ (sum_le_sum fun p hp => chen_prime_lower hX hp)
  simp only [← sum_div,← mul_sum]
  have hY := log_pos (one_lt_rpow hX (by norm_num : (0 : ℝ) < 0.16129))
  rw [le_div_iff₀ hY]
  have he := (div_lt_iff₀ hY).mp h
  have htri := mul_le_mul_of_nonneg_left (chen_triangle hX) hE.le
  unfold E at he htri
  linarith only [he,htri]

end PrimeGapChains
