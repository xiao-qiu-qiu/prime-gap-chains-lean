import ChannelBudget
import Mathlib.Analysis.Real.Sqrt

/-! Simultaneous choices of smooth channels and signed coefficients for finitely many colors. -/

open Finset Filter Real
open scoped ContDiff

namespace PrimeGapChains

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℕ}

structure RegionalBudget (ξ Λ : κ → ℝ) (τ : ℝ) (M : ℕ)
    (G : κ × Fin N → ℝ → ℝ) (b : κ × Fin N → ℝ) (d : κ × Fin N → ℕ)
    (a : κ × Fin N → ℝ) : Prop where
  compact : ∀ i, HasCompactSupport (G i)
  smooth : ∀ i, ContDiff ℝ ∞ (G i)
  at_zero : ∀ i, G i 0 = 1
  b_pos : ∀ i, 0 < b i
  vanish : ∀ i t, b i ≤ t → G i t = 0
  deriv_zero : ∀ i, deriv (G i) 0 = 0
  disjoint : ∀ i j, i.1 = j.1 → i ≠ j → ∀ t, 0 < t → deriv (G i) t * deriv (G j) t = 0
  energy_pos : ∀ i, 0 < energy (G i)
  degree : ∀ i, 2 * (a i ^ 2 * (ξ i.1 * energy (G i))) + M + 2 ≤ (d i : ℝ)
  budget : ∑ i, (d i : ℝ) * b i < τ
  target : ∀ c, ξ c * (1 + ∑ i with i.1 = c, a i) ^ 2 = Λ c
  abs_sum : ∀ c, (∑ i with i.1 = c, |a i|) = |√(Λ c / ξ c) - 1|

private theorem color_sum (hN : 0 < N) (v : κ → ℝ) (c : κ) :
    (∑ i : κ × Fin N with i.1 = c, v i.1 / N) = v c := by
  rw [sum_filter, Fintype.sum_prod_type]
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0)]

theorem eventually_regional_budget {ξ Λ : κ → ℝ} {τ : ℝ}
    (hξ : ∀ c, 0 < ξ c) (hΛ : ∀ c, 0 ≤ Λ c) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, ∃ G b d a, RegionalBudget (N := N) ξ Λ τ M G b d a := by
  let v (c : κ) := √(Λ c / ξ c) - 1
  let T := τ / (Fintype.card κ + 1 : ℝ)
  have hT : 0 < T := by unfold T; positivity
  have hall := eventually_all.mpr fun c => eventually_channel_budget (hξ c) (v c) hT
  filter_upwards [eventually_gt_atTop 0, hall] with N hN hn
  intro M
  choose G b d h using fun c => hn c M
  refine ⟨fun i => G i.1 i.2, fun i => b i.1 i.2, fun i => d i.1 i.2, fun i => v i.1 / N,
    fun i => (h i.1).compact i.2, fun i => (h i.1).smooth i.2, fun i => (h i.1).at_zero i.2,
    fun i => (h i.1).b_pos i.2, fun i => (h i.1).vanish i.2, fun i => (h i.1).deriv_zero i.2,
    ?_, fun i => (h i.1).energy_pos i.2, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, i⟩ ⟨c', j⟩ he hij
    change c = c' at he
    subst c'
    exact (h c).disjoint i j (fun e => hij (Prod.ext rfl e))
  · intro i
    simpa only [mul_assoc, mul_left_comm, mul_comm] using (h i.1).degree i.2
  · rw [Fintype.sum_prod_type]
    refine (sum_le_sum (s := univ) (fun c _ => (h c).budget.le)).trans_lt ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    have he : (Fintype.card κ + 1 : ℝ) * T = τ := mul_div_cancel₀ _ (by positivity)
    linarith
  · intro c
    rw [color_sum hN]
    unfold v
    rw [add_sub_cancel, sq_sqrt (div_nonneg (hΛ c) (hξ c).le), mul_div_cancel₀ _ (hξ c).ne']
  · intro c
    simp only [abs_div, Nat.abs_cast]
    exact color_sum hN (fun j => |v j|) c

end PrimeGapChains
