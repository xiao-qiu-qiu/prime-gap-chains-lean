import ShiftLoss
import ShiftBV
import CollisionSieve

open Finset Filter Real
open scoped Classical
namespace PrimeGapChains

private theorem shift_loss_split {ι : Type*} [Fintype ι] {X : ℝ} (hx : 0 < X)
    (D : Finset ℕ) (Q : Finset (ι → ℕ)) (a b : ℕ) (U : ι → ℕ) (J : ℕ) :
    (1 / X) * (∑ d ∈ D, (4 : ℝ) ^ d.primeFactors.card *
      ∑ q ∈ Q, ShiftModel.loss X a b U J d q) =
    2 * ((1 / X) * ∑ d ∈ D, (4 : ℝ) ^ d.primeFactors.card *
      ∑ q ∈ Q, |markedTupleCount X (extendTuple q d) (extendTuple U b) a -
        markedTupleMain X (extendTuple q d) (extendTuple U b) a|) +
    (∑ d ∈ D, 4 ^ d.primeFactors.card * ∑ q ∈ Q,
      if d.Coprime (univ.lcm q) then (0 : ℝ)
      else 1 / ((d.totient : ℝ) * (univ.lcm q).totient)) +
    (∑ d ∈ D, (4 : ℝ) ^ d.primeFactors.card / d.totient) *
      (∑ q ∈ Q, if J ≤ (univ.lcm q).primeFactors.card then
        (1 : ℝ) / (univ.lcm q).totient else 0) := by
  rw [mul_sum, mul_sum, mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [mul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  unfold ShiftModel.loss
  field_simp

private theorem shift_loss_absorb (A : ℕ) {t : ℝ} (ht : 259 ≤ t) :
    2 * (1 / t ^ (A + 1)) + 1 / t ^ (A + 1) + (1 + t) ^ 8 * (1 / t ^ (A + 9))
      ≤ 1 / t ^ A := by
  have h : 0 < t := by linarith
  have hp : (1 + t) ^ 8 ≤ (2 * t) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) _
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hp (by positivity))).trans ?_
  rw [pow_add t A 9, pow_succ]
  field_simp
  linarith

theorem sift_loss_budget (ι : Type*) [Fintype ι] (A : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ∃ L C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ᶠ X : ℝ in atTop,
      ∀ (D : Finset ℕ) (Q : Finset (ι → ℕ)) (U : ι → ℕ) (a b J : ℕ),
        (a : ℝ) ≤ H * log X → log X ^ L ≤ (2 : ℝ) ^ J →
        (∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ X ^ (0.499999 : ℝ) ∧
          ∀ p ∈ d.primeFactors, log X ^ C < (p : ℝ)) →
        (∀ q ∈ Q, (∀ i, Squarefree (q i)) ∧ ((∏ i, q i : ℕ) : ℝ) ≤ X ^ (0.00000075 : ℝ)) →
        (1 / X) * (∑ d ∈ D, (4 : ℝ) ^ d.primeFactors.card *
          ∑ q ∈ Q, ShiftModel.loss X a b U J d q) ≤ 1 / log X ^ A := by
  obtain ⟨L, htail⟩ := sift_tail ι (A + 9)
  obtain ⟨C₀, hcoll⟩ := sift_collision_bound ι (A + 1)
  refine ⟨L, C₀, fun C hC => ?_⟩
  filter_upwards [htail, hcoll C hC, sift_bv ι (A + 1) hH,
    eventually_ge_atTop 2, tendsto_log_atTop.eventually_ge_atTop 259] with X ht hc hv hx hl
  intro D Q U a b J ha hJ hD hQ
  have hx₁ : 1 ≤ X := by linarith
  have hD' (d : ℕ) (hd : d ∈ D) : (d : ℝ) ≤ X :=
    (hD d hd).2.1.trans (Real.rpow_le_self_of_one_le hx₁ (by norm_num))
  have hQ' (q : ι → ℕ) (hq : q ∈ Q) :
      (∀ i, Squarefree (q i)) ∧ ((∏ i, q i : ℕ) : ℝ) ≤ X :=
    ⟨(hQ q hq).1, (hQ q hq).2.trans (Real.rpow_le_self_of_one_le hx₁ (by norm_num))⟩
  have hv' := hv D Q U a b ha (fun d hd => ⟨(hD d hd).1, (hD d hd).2.1⟩) hQ
  have hc' := hc D Q (fun d hd => ⟨(hD d hd).1, hD' d hd, (hD d hd).2.2⟩) hQ'
  have hr := sift_reciprocal_bound hx (D := D) (fun d hd => ⟨(hD d hd).1, hD' d hd⟩)
  rw [shift_loss_split (by linarith)]
  refine le_trans ?_ (shift_loss_absorb A hl)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv' (by norm_num)) hc')
    (mul_le_mul hr (ht J Q hJ hQ') (sum_nonneg fun _ _ => by split <;> positivity)
      (by positivity))

end PrimeGapChains
