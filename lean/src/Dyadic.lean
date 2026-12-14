import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset Real
namespace PrimeGapChains

theorem level_eventually {s : ℝ} (hs : s < 1 / 2) (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, x ^ s ≤ √x / log x ^ B := by
  filter_upwards [eventually_gt_atTop 1,
    (isLittleO_log_rpow_rpow_atTop B (sub_pos.mpr hs)).bound zero_lt_one] with x hx he
  have hx' := zero_lt_one.trans hx
  have hl := log_pos hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at he
  rw [le_div_iff₀ (by positivity), sqrt_eq_rpow]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ x ^ s)).trans_eq (by
    rw [← rpow_add hx', add_sub_cancel])

theorem dyadic_transfer (E : ℝ → ℕ → ℝ) (F : ℝ → ℕ → ℕ → ℝ)
    (hpoint : ∀ {x y : ℝ}, y ∈ Set.Icc 2 x → ∀ {q a : ℕ}, 1 ≤ q → a.Coprime q →
      |F y q a| ≤ E x q) {A B C s : ℝ} (hA : 0 ≤ A) (hC : 0 < C)
    (hs : 0 < s) (hs' : s < 1 / 2)
    (hmean : ∀ {x Q : ℝ}, 2 ≤ x → 1 ≤ Q → Q ≤ √x / log x ^ B →
      ∑ q ∈ Icc 1 ⌊Q⌋₊, E x q ≤ C * x / log x ^ A) :
    ∀ᶠ X : ℝ in atTop, ∀ a : ℕ → ℕ, (∀ q ∈ Icc 1 ⌊X ^ s⌋₊, (a q).Coprime q) →
      ∑ q ∈ Icc 1 ⌊X ^ s⌋₊, |F (2 * X) q (a q) - F X q (a q)| ≤
        4 * C * X / log X ^ A := by
  have ht : Tendsto (fun X : ℝ => 2 * X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 2, ht.eventually (level_eventually hs' B)] with X hx he
  intro a ha
  have hx₁ : 1 < X := by linarith
  have hx₂ : X ≤ 2 * X := by linarith
  have hx₀ : 0 < X := by linarith
  have hl := log_pos hx₁
  have hq := (rpow_le_rpow hx₀.le hx₂ hs.le).trans he
  have hm := hmean (hx.trans hx₂) (one_le_rpow hx₁.le hs.le) hq
  calc
    _ ≤ ∑ q ∈ Icc 1 ⌊X ^ s⌋₊, 2 * E (2 * X) q := by
      refine sum_le_sum fun q h => ?_
      have hpos := (mem_Icc.mp h).1
      rw [two_mul (E (2 * X) q)]
      exact (abs_sub _ _).trans (add_le_add (hpoint ⟨hx.trans hx₂,le_rfl⟩ hpos (ha q h))
        (hpoint ⟨hx,hx₂⟩ hpos (ha q h)))
    _ ≤ 2 * (C * (2 * X) / log (2 * X) ^ A) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hm (by norm_num)
    _ ≤ 2 * (C * (2 * X) / log X ^ A) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (rpow_le_rpow hl.le (log_le_log hx₀ hx₂) hA)) (by norm_num)
    _ = _ := by ring

end PrimeGapChains
