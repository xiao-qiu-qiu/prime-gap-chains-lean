import AnalyticNumberTheory.PrimeDistribution.Chebyshev

open Finset Filter Real AnalyticNumberTheory.PrimeDistribution
open scoped Topology
noncomputable section
namespace PrimeGapChains

def chenBand (X : ℝ) : Finset ℕ :=
  (Icc 1 ⌊X ^ (0.177419 : ℝ)⌋₊).filter fun p =>
    p.Prime ∧ X ^ (0.16129 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < X ^ (0.177419 : ℝ)

theorem mem_chenBand {X : ℝ} {p : ℕ} :
    p ∈ chenBand X ↔ p.Prime ∧ X ^ (0.16129 : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) < X ^ (0.177419 : ℝ) := by
  rw [chenBand, mem_filter]
  exact and_iff_right_of_imp fun h => mem_Icc.mpr ⟨h.1.pos, Nat.le_floor h.2.2.le⟩

theorem chen_band_log {X : ℝ} {p : ℕ} (hX : 1 < X) (hp : p ∈ chenBand X) :
    log p / log (X ^ (0.16129 : ℝ)) ∈ Set.Ico (1 : ℝ) 1.1 := by
  obtain ⟨hp,hy,hz⟩ := mem_chenBand.mp hp
  have hx := zero_lt_one.trans hX
  have hY := one_lt_rpow hX (by norm_num : (0 : ℝ) < 0.16129)
  refine ⟨(one_le_div (log_pos hY)).mpr (log_le_log (zero_lt_one.trans hY) hy),
    (div_lt_iff₀ (log_pos hY)).mpr ?_⟩
  have h := log_lt_log (Nat.cast_pos.mpr hp.pos) hz
  rw [log_rpow hx] at h ⊢
  linarith

private theorem chen_log_ratio_lt : log (0.177419 / 0.16128) < 0.096 := by
  rw [log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 0.177419 / 0.16128)]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.096) 3)
  norm_num [sum_range_succ, Nat.factorial]

private theorem chen_mertens_error {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop,
      |∑ p ∈ Nat.primesLE ⌊X ^ a⌋₊, (p : ℝ)⁻¹ -
        (log (log (X ^ a)) + meisselMertensConstant)| <
        (0.096 - log (0.177419 / 0.16128)) / 2 := by
  have ht := tendsto_rpow_atTop ha
  have hlim : Tendsto (fun X : ℝ => (2 * mertensOneBound) / log (X ^ a))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp ht)
  filter_upwards [ht.eventually (eventually_ge_atTop 2),
    hlim.eventually (gt_mem_nhds (half_pos (sub_pos.mpr chen_log_ratio_lt)))] with X hX h
  exact (abs_mertens_two_sub_le hX).trans_lt h

theorem chen_band_recip_lt :
    ∀ᶠ X : ℝ in atTop, (∑ p ∈ chenBand X, (p : ℝ)⁻¹) < 0.096 := by
  filter_upwards [eventually_gt_atTop 1,
    chen_mertens_error (by norm_num : (0 : ℝ) < 0.16128),
    chen_mertens_error (by norm_num : (0 : ℝ) < 0.177419)] with X hX hY hZ
  let A := Nat.primesLE ⌊X ^ (0.16128 : ℝ)⌋₊
  let B := Nat.primesLE ⌊X ^ (0.177419 : ℝ)⌋₊
  have hy := rpow_lt_rpow_of_exponent_lt hX (by norm_num : (0.16128 : ℝ) < 0.16129)
  have hz := rpow_lt_rpow_of_exponent_lt hX (by norm_num : (0.16129 : ℝ) < 0.177419)
  have hx := zero_lt_one.trans hX
  have hA : A ⊆ B := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono (hy.trans hz).le), hp.2⟩
  have hsub : chenBand X ⊆ B \ A := by
    intro p hp
    obtain ⟨hp,hl,hu⟩ := mem_chenBand.mp hp
    apply Finset.mem_sdiff.mpr
    rw [Nat.mem_primesLE, Nat.mem_primesLE]
    refine ⟨⟨Nat.le_floor hu.le,hp⟩,fun h => ?_⟩
    exact (hy.trans_le hl).not_ge ((Nat.le_floor_iff (by positivity)).mp h.1)
  have he : log (log (X ^ (0.177419 : ℝ))) - log (log (X ^ (0.16128 : ℝ))) =
      log (0.177419 / 0.16128) := by
    rw [log_rpow hx, log_rpow hx, log_mul (by norm_num) (log_pos hX).ne',
      log_mul (by norm_num) (log_pos hX).ne', log_div (by norm_num) (by norm_num)]
    ring
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))) ?_
  have hsum := sum_sdiff (f := fun p : ℕ => (p : ℝ)⁻¹) hA
  unfold A B at hsum ⊢
  linarith only [hsum,he,(abs_lt.mp hY).1,(abs_lt.mp hZ).2]

end PrimeGapChains
