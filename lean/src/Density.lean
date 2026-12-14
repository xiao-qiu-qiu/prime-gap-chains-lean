import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.FieldSimp

open Filter Real
namespace PrimeGapChains

/-- Chebyshev's upper bound suffices to pass from every dyadic interval
to every sufficiently long initial segment of the prime indices. -/
theorem index_density {k : ℕ} (hk : 0 < k) (P : ℕ → Prop) [DecidablePred P]
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∃ s : Finset ℕ,
      c * X / log X ≤ s.card ∧ ∀ n ∈ s,
        (X < (Nat.nth Nat.Prime n : ℝ) ∧ (Nat.nth Nat.Prime (n+k) : ℝ) ≤ 2 * X) ∧ P n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      δ * N ≤ (((Finset.range N).filter P).card : ℝ) := by
  obtain ⟨c,hc,h⟩ := h
  have hB : 0 < log 4 + 1 := by positivity
  refine ⟨c / (2 * (log 4 + 1)), by positivity, ?_⟩
  have hm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ht : Tendsto (fun n => (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop 2),
    ht.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one),
    (ht.atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually h] with N hp hπ hs
  obtain ⟨s,hs,hs'⟩ := hs
  rw [Nat.floor_natCast] at hπ
  have hN : N ≤ Nat.primeCounting (Nat.nth Nat.Prime N) :=
    (Nat.primeCounting'_nth_eq N).symm.le.trans (Nat.monotone_primeCounting' (Nat.le_succ _))
  let p : ℝ := Nat.nth Nat.Prime N
  change 2 < p at hp
  have hlog : 0 < log (p/2) := log_pos (by linarith)
  have hl : log (p/2) ≤ log p := log_le_log (by linarith) (by linarith)
  calc
    _ ≤ c / (2 * (log 4 + 1)) * ((log 4 + 1) * p / log p) :=
      mul_le_mul_of_nonneg_left (le_trans (by exact_mod_cast hN) hπ) (by positivity)
    _ = c * (p/2) / log p := by field_simp
    _ ≤ c * (p/2) / log (p/2) := div_le_div_of_nonneg_left (by positivity) hlog hl
    _ ≤ s.card := hs
    _ ≤ _ := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro n hn
      obtain ⟨⟨_,hend⟩,hP⟩ := hs' n hn
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hend
      have hn' : n+k ≤ N := hm.le_iff_le.mp (by exact_mod_cast hend)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hP⟩

end PrimeGapChains
