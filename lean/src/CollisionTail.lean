import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq

/-!
# Large collision primes of a tuple of shifts

Distinctness is essential for the difference product to be positive. The
bound at the cutoff `log L / 4` is uniform in the shifts in `[0, H * L]`.
-/

open Finset Filter Real
open scoped Topology

namespace PrimeGapChains

variable {s : ℕ} {a : Fin s → ℕ} {p : ℕ} {y L H : ℝ}

def shiftPairs (s : ℕ) : Finset (Fin s × Fin s) :=
  univ.filter (fun ij => ij.1 < ij.2)

def differenceProduct (a : Fin s → ℕ) : ℕ :=
  ∏ ij ∈ shiftPairs s, Nat.dist (a ij.1) (a ij.2)

theorem differenceProduct_pos (ha : Function.Injective a) : 0 < differenceProduct a := by
  apply prod_pos
  intro ij hij
  exact Nat.dist_pos_of_ne (ha.ne (mem_filter.mp hij).2.ne)

theorem prime_dvd_differenceProduct_iff (hp : p.Prime) :
    p ∣ differenceProduct a ↔ ∃ i j, i < j ∧ a i ≡ a j [MOD p] := by
  have hdist : ∀ u v : ℕ, p ∣ Nat.dist u v ↔ u ≡ v [MOD p] := by
    intro u v
    rcases le_total u v with h | h
    · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
    · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.modEq_iff_dvd' h]
      exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  rw [differenceProduct, hp.prime.dvd_finsetProd_iff]
  simp only [shiftPairs, mem_filter, mem_univ, true_and, hdist, Prod.exists]

noncomputable def collisionTail (a : Fin s → ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ (differenceProduct a).primeFactors.filter (fun p : ℕ => y < (p : ℝ)), (p : ℝ)⁻¹

/-- Each large prime costs at most its logarithm divided by `y log y`. -/
theorem collisionTail_le (ha : Function.Injective a) (hy : 1 < y) :
    collisionTail a y ≤ log (differenceProduct a) / (y * log y) := by
  let P := (differenceProduct a).primeFactors.filter (fun p : ℕ => y < (p : ℝ))
  have hy' := zero_lt_one.trans hy
  have hlog := log_pos hy
  have hpos : ∀ p ∈ P, 0 < (p : ℝ) := fun _ hp => hy'.trans (mem_filter.mp hp).2
  have hd : (∏ p ∈ P, p) ∣ differenceProduct a :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd _)
  apply (le_div_iff₀ (mul_pos hy' hlog)).mpr
  unfold collisionTail
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ P, log p := by
      apply sum_le_sum
      intro p hp
      have hpy : y < (p : ℝ) := (mem_filter.mp hp).2
      rw [inv_mul_le_iff₀ (hpos p hp)]
      exact mul_le_mul hpy.le (log_le_log hy' hpy.le) hlog.le (hpos p hp).le
    _ = log (∏ p ∈ P, (p : ℝ)) := (log_prod fun p hp => (hpos p hp).ne').symm
    _ ≤ _ := by
      apply log_le_log (prod_pos hpos)
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd (differenceProduct_pos ha) hd)

theorem log_differenceProduct_le (ha : Function.Injective a) (hL : 1 < L) (hH : H ≤ L)
    (hbound : ∀ i, (a i : ℝ) ≤ H * L) :
    log (differenceProduct a) ≤ (shiftPairs s).card * (2 * log L) := by
  have hL' := zero_lt_one.trans hL
  have hpos : (0 : ℝ) < differenceProduct a := by exact_mod_cast differenceProduct_pos ha
  have hb : ∀ i, (a i : ℝ) ≤ L ^ 2 := fun i =>
    (hbound i).trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hH hL'.le)
  have hprod : (differenceProduct a : ℝ) ≤ (L ^ 2) ^ (shiftPairs s).card := by
    rw [differenceProduct, Nat.cast_prod, ← prod_const]
    apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    intro ij _
    rcases le_total (a ij.1) (a ij.2) with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (hb _)
    · rw [Nat.dist_eq_sub_of_le_right h]
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (hb _)
  simpa only [log_pow, Nat.cast_ofNat] using log_le_log hpos hprod

theorem collisionTail_uniform (ha : Function.Injective a) (hH : H ≤ L)
    (hbound : ∀ i, (a i : ℝ) ≤ H * L) (hL : 1 < L) (hy : 1 < log L / 4) :
    collisionTail a (log L / 4) ≤ 8 * (shiftPairs s).card / log (log L / 4) := by
  have hl := log_pos hL
  have hly := log_pos hy
  refine (collisionTail_le ha hy).trans ?_
  refine (div_le_div_of_nonneg_right (log_differenceProduct_le ha hL hH hbound)
    (by positivity : 0 ≤ log L / 4 * log (log L / 4))).trans_eq ?_
  field_simp
  ring

/-- A single cutoff in `L` works for all distinct tuples in the given box. -/
theorem eventually_collisionTail_lt (s : ℕ) (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ a : Fin s → ℕ, Function.Injective a →
      (∀ i, (a i : ℝ) ≤ H * L) → collisionTail a (log L / 4) < ε := by
  have hy := tendsto_log_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have htail : Tendsto (fun L : ℝ => 8 * (shiftPairs s).card / log (log L / 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp hy)
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop H,
    hy.eventually (eventually_gt_atTop 1), htail.eventually (gt_mem_nhds hε)] with L hL hH hcut hεL
  intro a ha hb
  exact (collisionTail_uniform ha hH hb hL hcut).trans_lt hεL

theorem tendsto_collisionTail {α : Type*} {l : Filter α} {scale : α → ℝ}
    {shifts : α → Fin s → ℕ} (hscale : Tendsto scale l atTop)
    (hinj : ∀ᶠ x in l, Function.Injective (shifts x))
    (hb : ∀ᶠ x in l, ∀ i, (shifts x i : ℝ) ≤ H * scale x) :
    Tendsto (fun x => collisionTail (shifts x) (log (scale x) / 4)) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    apply Eventually.of_forall
    intro x
    apply hr.trans_le
    unfold collisionTail
    exact sum_nonneg fun _ _ => by positivity
  · intro r hr
    filter_upwards [hscale.eventually (eventually_collisionTail_lt s H hr), hinj, hb]
      with x h hx hbx
    exact h _ hx hbx

end PrimeGapChains
