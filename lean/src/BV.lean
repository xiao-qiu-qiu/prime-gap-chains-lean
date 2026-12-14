import Dyadic
import AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovPrimeCounting

open Filter Finset Real AnalyticNumberTheory.PrimeDistribution
namespace PrimeGapChains

/-- Uniform in a separately chosen reduced residue for every modulus, including one. -/
theorem dyadic_bv {s A : ℝ} (hs : 0 < s) (hs' : s < 1 / 2) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ a : ℕ → ℕ,
      (∀ q ∈ Icc 1 ⌊X ^ s⌋₊, (a q).Coprime q) →
      ∑ q ∈ Icc 1 ⌊X ^ s⌋₊, |piAP (2 * X) q (a q) - piAP X q (a q) -
        (logIntegral (2 * X) - logIntegral X) / q.totient| ≤ C * X / log X ^ A := by
  obtain ⟨B,_,C,hC,h⟩ := bombieriVinogradov_piAP A
  refine ⟨4*C,by positivity,?_⟩
  have he := dyadic_transfer maximalPiAPError (fun y q b => piAP y q b - logIntegral y / q.totient)
    (fun {_ _} hy {_ _} hq hb => abs_piAP_sub_le_maximalPiAPError hy hq hb)
    hA.le hC hs hs' (B := B) h
  filter_upwards [he] with X hx
  intro a ha
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (hx a ha)
  intro q _
  rw [sub_div]
  congr 1
  ring

end PrimeGapChains
