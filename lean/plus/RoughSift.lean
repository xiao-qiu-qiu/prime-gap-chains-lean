import RoughHarmonic
import SiftRange
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Real Filter AnalyticNumberTheory.PrimeDistribution
open scoped Topology
noncomputable section
namespace PrimeGapChains

private def roughV (x : ℝ) := ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹)

private theorem roughV_pos (x : ℝ) : 0 < roughV x := by
  apply prod_pos
  intro p hp
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀
    (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt))

private theorem rough_euler_le {w z : ℝ} (hw : 2 ≤ w) (hz : w ≤ z / 2) :
    siftEuler w z ≤ roughV (z / 2) / roughV w := by
  let A := Nat.primesLE ⌊w⌋₊
  let B := Nat.primesLE ⌊z / 2⌋₊
  have hAB : A ⊆ B := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hz),hp.2⟩
  have hs : B \ A ⊆ siftPrimes w z := by
    intro p hp
    obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hp
    rw [Nat.mem_primesLE] at hp hn
    exact mem_siftPrimes.mpr ⟨hp.2,lt_of_not_ge (fun h => hn ⟨Nat.le_floor h,hp.2⟩),
      ((Nat.le_floor_iff (by linarith : 0 ≤ z / 2)).mp hp.1).trans_lt (by linarith)⟩
  have hpos (p : ℕ) (hp : p ∈ siftPrimes w z) : 2 < (p : ℝ) :=
    hw.trans_lt (mem_siftPrimes.mp hp).2.1
  calc
    _ ≤ ∏ p ∈ siftPrimes w z, (1 - (p : ℝ)⁻¹) := by
      apply prod_le_prod₀
      · intro p hp
        have := hpos p hp
        exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith))
      intro p hp
      have := hpos p hp
      rw [← one_div (p : ℝ)]
      exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith : 0 < (p : ℝ) - 1)
        (by linarith : (p : ℝ) - 1 ≤ p)) _
    _ ≤ ∏ p ∈ B \ A, (1 - (p : ℝ)⁻¹) := by
      apply prod_le_prod_of_subset_of_le_one₀ hs
      · exact fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [hpos p hp]))
      exact fun p _ _ => sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg p))
    _ = _ := (eq_div_iff (roughV_pos w).ne').mpr (prod_sdiff hAB)

private theorem rough_scales (C : ℕ) (hC : 2 ≤ C) :
    ∀ᶠ X : ℝ in atTop, 2 ≤ log X ^ C ∧ log X ^ C ≤ X ^ (0.1 : ℝ) ∧
      log X ^ C ≤ X ^ (0.16129 : ℝ) / 2 := by
  have ht : Tendsto (fun X : ℝ => log X ^ C) atTop atTop :=
    (tendsto_pow_atTop (by omega : C ≠ 0)).comp tendsto_log_atTop
  filter_upwards [eventually_gt_atTop 1,ht.eventually (eventually_ge_atTop 2),
    (isLittleO_log_rpow_rpow_atTop C (by norm_num : (0 : ℝ) < 0.1)).bound
      (by norm_num : (0 : ℝ) < 1/2)] with X hX hw h
  have hx := zero_lt_one.trans hX
  have hl := log_pos hX
  rw [rpow_natCast,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at h
  have hs := rpow_le_rpow_of_exponent_le hX.le (by norm_num : (0.1 : ℝ) ≤ 0.16129)
  exact ⟨hw,by linarith,by linarith⟩

private theorem rough_log_pow_small (C n : ℕ) :
    Tendsto (fun X : ℝ => log (log X ^ C) ^ n / log X) atTop (𝓝 0) := by
  have h0 := (isLittleO_log_rpow_rpow_atTop n (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have h := (h0.comp tendsto_log_atTop).const_mul ((C : ℝ) ^ n)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with X
  simp only [Function.comp_apply, rpow_natCast, rpow_one, log_pow, mul_pow, mul_div_assoc]

private theorem rough_main_limit (C : ℕ) (hC : 2 ≤ C) :
    Tendsto (fun X : ℝ =>
      let w := log X ^ C
      let T := X ^ (0.16129 : ℝ) / 2
      (roughV w * (1 + log (X ^ (0.1 : ℝ))) + (1 + log w)) * (roughV T / roughV w))
      atTop (𝓝 ((0.1 / 0.16129) * exp (-eulerMascheroniConstant))) := by
  let w := fun X : ℝ => log X ^ C
  let T := fun X : ℝ => X ^ (0.16129 : ℝ) / 2
  have hw : Tendsto w atTop atTop :=
    (tendsto_pow_atTop (by omega : C ≠ 0)).comp tendsto_log_atTop
  have ht : Tendsto T atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.16129)).atTop_div_const (by norm_num)
  have hVw : Tendsto (fun X => log (w X) * roughV (w X)) atTop (𝓝 (exp (-eulerMascheroniConstant))) :=
    mertens_third_theorem_tendsto.comp hw
  have hVt : Tendsto (fun X => log (T X) * roughV (T X)) atTop (𝓝 (exp (-eulerMascheroniConstant))) :=
    mertens_third_theorem_tendsto.comp ht
  have hden : Tendsto (fun X => log (T X) / log X) atTop (𝓝 0.16129) := by
    have h : Tendsto (fun X : ℝ => 0.16129 - log 2 / log X) atTop (𝓝 (0.16129 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_log_atTop)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 1] with X hX
    have hx := zero_lt_one.trans hX
    unfold T
    rw [log_div (by positivity) (by norm_num),log_rpow hx,sub_div,mul_div_cancel_right₀ _ (log_pos hX).ne']
  have hnum : Tendsto (fun X : ℝ => (1 + log (X ^ (0.1 : ℝ))) / log X) atTop (𝓝 0.1) := by
    have h : Tendsto (fun X : ℝ => 1 / log X + 0.1) atTop (𝓝 (0 + 0.1)) :=
      (tendsto_const_nhds.div_atTop tendsto_log_atTop).add_const _
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 1] with X hX
    rw [log_rpow (zero_lt_one.trans hX),add_div,mul_div_cancel_right₀ _ (log_pos hX).ne']
  have herr := ((rough_log_pow_small C 1).add (rough_log_pow_small C 2)).div hVw (exp_pos _).ne'
  have h := (hnum.add herr).mul (hVt.div hden (by norm_num))
  rw [zero_add,zero_div,add_zero,show (0.1 : ℝ) * (exp (-eulerMascheroniConstant) / 0.16129) =
    (0.1 / 0.16129) * exp (-eulerMascheroniConstant) by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1,hw.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_gt_atTop 1)] with X hX hwX htX
  have h1 := (log_pos hX).ne'
  have h2 := (log_pos hwX).ne'
  have h3 := (log_pos htX).ne'
  have h4 := (roughV_pos (w X)).ne'
  dsimp only [w,T,Pi.div_apply] at h2 h3 h4 ⊢
  field_simp

theorem rough_sift_bound (C : ℕ) (hC : 2 ≤ C) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, let w := log X ^ C
      roughHarmonic w (X ^ (0.1 : ℝ)) * siftEuler w (X ^ (0.16129 : ℝ)) ≤
        (0.1 / 0.16129) * exp (-eulerMascheroniConstant) + η := by
  filter_upwards [rough_scales C hC, (rough_main_limit C hC).eventually
    (ge_mem_nhds (lt_add_of_pos_right _ hη))] with X hx hlim
  obtain ⟨hw,hR,hz⟩ := hx
  exact le_trans (mul_le_mul (roughHarmonic_le hw hR) (rough_euler_le hw hz)
    (siftEuler_pos hw _).le ((roughHarmonic_nonneg _ _).trans (roughHarmonic_le hw hR))) hlim

end PrimeGapChains
