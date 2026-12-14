import Pointwise
import TupleGrouping

open Finset Real
noncomputable section
namespace PrimeGapChains

namespace SiftCollision

theorem reciprocal {X : ℝ} (hx : 2 ≤ X) (b : ℕ) {D : Finset ℕ}
    (hD : D ⊆ Icc 1 ⌊X⌋₊) :
    (∑ d ∈ D, (b : ℝ) ^ d.primeFactors.card / d) ≤ (1 + log X) ^ b := by
  have hN : (0 : ℝ) < ⌊X⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr (by linarith))
  exact (reciprocal_log_bound b hD).trans (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (log_le_log hN (Nat.floor_le (by linarith)))) _)

theorem totient_term (b : ℕ) {q : ℕ} (hq : 0 < q) :
    (b : ℝ) ^ q.primeFactors.card / q.totient ≤
      ((b * 2 : ℕ) : ℝ) ^ q.primeFactors.card / q := by
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have h : (q : ℝ) ≤ (q.totient : ℝ) * 2 ^ q.primeFactors.card := by
    exact_mod_cast totient_lower q
  rw [div_le_div_iff₀ hφ (Nat.cast_pos.mpr hq), Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

theorem reciprocal_totient {X : ℝ} (hx : 2 ≤ X) (b : ℕ) {D : Finset ℕ}
    (hD : ∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ X) :
    (∑ d ∈ D, (b : ℝ) ^ d.primeFactors.card / d.totient) ≤ (1 + log X) ^ (b * 2) := by
  have hsub : D ⊆ Icc 1 ⌊X⌋₊ := fun d hd => mem_Icc.mpr
    ⟨Nat.pos_of_ne_zero (hD d hd).1.ne_zero, Nat.le_floor (hD d hd).2⟩
  exact (sum_le_sum fun d hd => totient_term b (mem_Icc.mp (hsub hd)).1).trans
    (reciprocal hx _ hsub)

/-- Removing one prescribed prime is injective on its multiples. -/
theorem reciprocal_hit {X : ℝ} (hx : 2 ≤ X) {b p : ℕ} (hb : 1 ≤ b) (hp : p.Prime) :
    (∑ q ∈ Icc 1 ⌊X⌋₊ with p ∣ q, (b : ℝ) ^ q.primeFactors.card / q) ≤
      b / (p : ℝ) * (1 + log X) ^ b := by
  let T := (Icc 1 ⌊X⌋₊).filter (fun q => p ∣ q)
  have hi : Set.InjOn (fun q => q / p) T := by
    intro i hi j hj he
    rw [← Nat.mul_div_cancel' (mem_filter.mp hi).2, ← Nat.mul_div_cancel' (mem_filter.mp hj).2]
    exact congrArg (p * ·) he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal hx b (Subset.refl _))
    (by positivity : 0 ≤ b / (p : ℝ)))
  rw [mul_sum]
  refine sum_le_sum_of_injOn (fun q => q / p) hi ?_ ?_ (fun _ _ _ => by positivity)
  · intro n hn
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
    obtain ⟨hq,hdiv⟩ := mem_filter.mp hq
    obtain ⟨hq₀,hq'⟩ := mem_Icc.mp hq
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq₀ hdiv) hp.pos,
      (Nat.div_le_self _ _).trans hq'⟩
  · intro q hq
    obtain ⟨hq,hdiv⟩ := mem_filter.mp hq
    have hq₀ := (mem_Icc.mp hq).1
    have hr := Nat.div_pos (Nat.le_of_dvd hq₀ hdiv) hp.pos
    have he := Nat.mul_div_cancel' hdiv
    have hcard : q.primeFactors.card ≤ 1 + (q / p).primeFactors.card := by
      calc
        _ = (p * (q / p)).primeFactors.card := congrArg (fun n : ℕ => n.primeFactors.card) he.symm
        _ ≤ _ := by
          rw [Nat.primeFactors_mul hp.ne_zero hr.ne', hp.primeFactors]
          simpa only [card_singleton] using card_union_le ({p} : Finset ℕ) (q / p).primeFactors
    rw [div_mul_div_comm, ← Nat.cast_mul, he, ← pow_succ']
    rw [add_comm] at hcard
    exact div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by exact_mod_cast hb : 1 ≤ (b : ℝ)) hcard) (by positivity)

end SiftCollision

theorem sift_reciprocal_bound {X : ℝ} (hx : 2 ≤ X) {D : Finset ℕ}
    (hD : ∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ X) :
    (∑ d ∈ D, (4 : ℝ) ^ d.primeFactors.card / d.totient) ≤ (1 + log X) ^ 8 := by
  simpa using SiftCollision.reciprocal_totient hx 4 hD

end PrimeGapChains
