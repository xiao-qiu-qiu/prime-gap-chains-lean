import BV
import WeightedError
import Pointwise

open Filter Finset Real AnalyticNumberTheory.PrimeDistribution
namespace PrimeGapChains

noncomputable def apError (X : ℝ) (q b : ℕ) : ℝ :=
  |piAP (2*X) q b - piAP X q b - (logIntegral (2*X) - logIntegral X) / q.totient|

theorem weighted_bv (A B : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ a : ℕ → ℕ,
      (∀ q ∈ Icc 1 ⌊X ^ s⌋₊, (a q).Coprime q) →
      log X / X * (∑ q ∈ Icc 1 ⌊X ^ s⌋₊, (B : ℝ) ^ q.primeFactors.card * apError X q (a q))
        ≤ C / log X ^ A := by
  let t := 2 * B ^ 2 + 2 * (A + 1)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨C,hC,h⟩ := dyadic_bv hs hs' (Nat.cast_pos.mpr ht)
  refine ⟨√(C * (2 * 3 * 2 ^ (2 * B ^ 2))), by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2, tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X hx hx₂ hl
  intro a ha
  have hx₀ : 0 < X := by linarith
  have hn : 0 < ⌊X⌋₊ := Nat.floor_pos.mpr (by linarith)
  have he : X ^ s ≤ X := by
    simpa using rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) (by linarith : s ≤ 1)
  have hsub : Icc 1 ⌊X ^ s⌋₊ ⊆ Icc 1 ⌊X⌋₊ := Icc_subset_Icc le_rfl (Nat.floor_mono he)
  apply weighted_error_scale A B (Δ := fun q => apError X q (a q)) hsub
    (fun _ _ => abs_nonneg _) hx₀ (log_le_log (Nat.cast_pos.mpr hn) (Nat.floor_le hx₀.le))
    hl hC.le (by norm_num : (0:ℝ) ≤ 3)
  · simpa only [rpow_natCast, apError, t] using hx a ha
  · intro q hq
    obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (hsub hq)
    exact ap_pointwise hx₂ hl hq₁ ((Nat.cast_le.mpr hq₂).trans (Nat.floor_le hx₀.le)) (a q)

end PrimeGapChains
