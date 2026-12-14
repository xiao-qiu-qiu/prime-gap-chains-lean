import SiftRange
import AnalyticNumberTheory.SieveMethods.LinearSieveTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Finset Real AnalyticNumberTheory.SieveMethods
open scoped Topology
noncomputable section
namespace PrimeGapChains

/-- Removing the primes through `w` costs at most `log w` on the lower side
of the logarithmic mass estimate. The upper bound stays uniform. -/
theorem sift_truncated_log_mass {P : Finset ℕ} {g : ℕ → ℝ} {w z K : ℝ}
    (hw : 2 ≤ w) (hK : 0 ≤ K) (hg : ∀ p ∈ P, 0 ≤ g p * log p)
    (H : ∀ u v : ℝ, 2 ≤ u → u ≤ v → v ≤ z →
      (∑ p ∈ P.filter (fun p : ℕ => u ≤ p ∧ (p : ℝ) < v), g p * log p) - log (v / u)
        ∈ Set.Icc (-K) K) :
    ∀ u v : ℝ, 2 ≤ u → u ≤ v → v ≤ z →
      (∑ p ∈ (P.filter (fun p : ℕ => w < p)).filter (fun p : ℕ => u ≤ p ∧ (p : ℝ) < v),
        g p * log p) -
        log (v / u) ∈ Set.Icc (-(K + log w)) K := by
  intro u v hu huv hv
  let B := (P.filter (fun p : ℕ => w < p)).filter (fun p : ℕ => u ≤ p ∧ (p : ℝ) < v)
  have hu₀ : 0 < u := by linarith
  have hv₀ := hu₀.trans_le huv
  have hw₀ : 0 < w := by linarith
  have hnn (p : ℕ) (hp : p ∈ B) : 0 ≤ g p * log p :=
    hg p (mem_filter.mp (mem_filter.mp hp).1).1
  constructor
  · let t := max u (2 * w)
    have ht : u ≤ t := le_max_left _ _
    have ht₀ := hu₀.trans_le ht
    have htw : t / u ≤ w := by
      apply (div_le_iff₀ hu₀).mpr
      exact max_le (le_mul_of_one_le_left hu₀.le (by linarith))
        (by nlinarith [mul_nonneg hw₀.le (sub_nonneg.mpr hu)])
    by_cases htv : t ≤ v
    · have hsub : P.filter (fun p : ℕ => t ≤ p ∧ (p : ℝ) < v) ⊆ B := by
        intro p hp
        obtain ⟨hp, htp, hpv⟩ := mem_filter.mp hp
        have hwp : w < p := lt_of_lt_of_le (by linarith : w < 2 * w)
          ((le_max_right _ _).trans htp)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hwp⟩, ht.trans htp, hpv⟩
      have hs := sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnn p hp)
      have hl := (H t v (hu.trans ht) htv hv).1
      have hd := log_le_log (div_pos ht₀ hu₀) htw
      rw [log_div hv₀.ne' hu₀.ne']
      rw [log_div hv₀.ne' ht₀.ne'] at hl
      rw [log_div ht₀.ne' hu₀.ne'] at hd
      linarith only [hs, hl, hd]
    · have hd := log_le_log (div_pos hv₀ hu₀)
        ((div_le_div_of_nonneg_right (le_of_not_ge htv) hu₀.le).trans htw)
      linarith only [hd, hK, sum_nonneg hnn]
  · have hsub : B ⊆ P.filter (fun p : ℕ => u ≤ p ∧ (p : ℝ) < v) := by
      intro p hp
      obtain ⟨hp, hb⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1, hb⟩
    have hs := sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp _ => hg p (mem_filter.mp hp).1)
    linarith only [hs, (H u v hu huv hv).2]

theorem sift_error_eventually (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, c * (log (log y)) ^ (-(3 / 10 : ℝ)) ≤ ε := by
  have ht : Tendsto (fun y => c * (log (log y)) ^ (-(3 / 10 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 10)).comp
        (tendsto_log_atTop.comp tendsto_log_atTop)).const_mul c
  exact ht.eventually_le_const hε

theorem sift_profile_compare {y z u : ℝ} (hz : 2 ≤ z) (hu : 1 ≤ u) (huy : z ^ u ≤ y) :
    z ≤ y ∧ linearSieveLower u ≤ linearSieveLower (log y / log z) ∧
      linearSieveUpper (log y / log z) ≤ linearSieveUpper u := by
  have hz₁ : 1 < z := by linarith
  have hz₀ := zero_lt_one.trans hz₁
  have hzy : z ≤ y := (Real.self_le_rpow_of_one_le hz₁.le hu).trans huy
  have huv : u ≤ log y / log z := by
    rw [le_div_iff₀ (log_pos hz₁), ← log_rpow hz₀]
    exact log_le_log (Real.rpow_pos_of_pos hz₀ u) huy
  have hlo : Monotone (linearSieveProfile false) := linearSieveProfile_mono false
  have hhi : Antitone (linearSieveProfile true) := linearSieveProfile_mono true
  refine ⟨hzy, ?_⟩
  simpa only [linearSieveProfile, linearSieveLower, linearSieveUpper,
    max_eq_right hu, max_eq_right (hu.trans huv)] using
    And.intro (hlo huv) (hhi huv)

end PrimeGapChains
