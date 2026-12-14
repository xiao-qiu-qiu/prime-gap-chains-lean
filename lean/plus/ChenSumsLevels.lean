import ChenSumsDefs
import SiftChen

open Filter Finset Real AnalyticNumberTheory.SieveMethods
open scoped Topology
noncomputable section
namespace PrimeGapChains.ChenSums

theorem level_first {X : ℝ} (hX : 1 < X) :
    (X ^ (0.16129 : ℝ)) ^ (3.1 : ℝ) = X ^ (0.499999 : ℝ) := by
  rw [← Real.rpow_mul (by linarith), show (0.16129 : ℝ) * 3.1 = 0.499999 by norm_num]

theorem level_second {X : ℝ} {p : ℕ} (hX : 1 < X) (hp : p ∈ chenBand X) :
    1 ≤ 3.1 - log p / log (X ^ (0.16129 : ℝ)) ∧
    (X ^ (0.16129 : ℝ)) ^ (3.1 - log p / log (X ^ (0.16129 : ℝ))) =
      X ^ (0.499999 : ℝ) / p := by
  have hY := one_lt_rpow hX (by norm_num : (0 : ℝ) < 0.16129)
  refine ⟨by linarith [(chen_band_log hX hp).2], ?_⟩
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr (mem_chenBand.mp hp).1.pos
  rw [Real.rpow_sub (by linarith), level_first hX, Real.rpow_def_of_pos
    (show 0 < X ^ (0.16129 : ℝ) by linarith), mul_div_cancel₀ _ (log_pos hY).ne',
    Real.exp_log hp₀]

theorem levels (C : ℕ) (hC : 2 ≤ C) :
    ∀ᶠ X : ℝ in atTop, 2 ≤ (log X) ^ C ∧ (log X) ^ C < X ^ (0.16129 : ℝ) ∧
      ∀ y : ℝ, X ^ (0.16129 : ℝ) ≤ y → y ≤ X →
        log ((log X) ^ C) ≤ log y / (log (log y)) ^ 5 := by
  have hC₀ : 0 < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hsmall := (isLittleO_log_rpow_rpow_atTop (C : ℝ)
    (by norm_num : (0 : ℝ) < 0.16129)).bound (by norm_num : (0 : ℝ) < 1/2)
  have hpow := (isLittleO_log_rpow_rpow_atTop (6 : ℕ)
    (show (0 : ℝ) < 1 by norm_num)).bound (by positivity : (0 : ℝ) < 0.16129 / C)
  filter_upwards [eventually_gt_atTop 1, tendsto_log_atTop.eventually_ge_atTop 2, hsmall,
    tendsto_log_atTop.eventually hpow,
    (tendsto_log_atTop.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.16129))).eventually
      (eventually_gt_atTop 1)] with X hX hl hs hb hY
  have hx := zero_lt_one.trans hX
  have hl₀ := log_pos hX
  have hll := log_pos (show 1 < log X by linarith)
  have hX' : 0 < X ^ (0.16129 : ℝ) := by positivity
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos hX',
    abs_of_pos (pow_pos hl₀ C)] at hs
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, abs_of_pos hl₀,
    abs_of_pos (pow_pos hll 6)] at hb
  refine ⟨hl.trans (le_self_pow₀ (by linarith) (by omega)), by linarith, ?_⟩
  intro y hy hy'
  have hy₀ := hX'.trans_le hy
  have hly := log_le_log hX' hy
  have hly' : 1 < log y := lt_of_lt_of_le hY hly
  have hll' := log_pos hly'
  have hh := log_le_log (zero_lt_one.trans hly') (log_le_log hy₀ hy')
  rw [log_pow, le_div_iff₀ (pow_pos hll' 5)]
  calc
    _ ≤ (C : ℝ) * log (log X) * log (log X) ^ 5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hll'.le hh 5) (by positivity)
    _ = (C : ℝ) * log (log X) ^ 6 := by ring
    _ ≤ (C : ℝ) * (0.16129 / C * log X) := mul_le_mul_of_nonneg_left hb hC₀.le
    _ = log (X ^ (0.16129 : ℝ)) := by rw [Real.log_rpow hx]; field_simp
    _ ≤ log y := hly

end PrimeGapChains.ChenSums
