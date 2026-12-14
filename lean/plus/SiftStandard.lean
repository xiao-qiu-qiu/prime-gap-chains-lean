import SiftTransfer
import AnalyticNumberTheory.SieveMethods.LinearSieve

open Filter Finset AnalyticNumberTheory.SieveMethods
noncomputable section
namespace PrimeGapChains

/-- Real-weight version of the fixed-discrepancy linear sieve. Only the density
from `data` matters. Both the support and the main-term parameter are free. -/
theorem weighted_linear_sieve_bounds {Ω : Type*} {L K B ε : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ (data : SieveData) (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, data.density p ≤ 1 - 1 / B) → SieveLogMassBounds P data.density 2 z L K →
      ∀ u : ℝ, 1 ≤ u → ∀ (s : Finset Ω) (f : Ω → ℕ) (W : Ω → ℝ) (A : ℝ),
        (∀ i ∈ s, 0 ≤ W i) → 0 ≤ A →
        let V := sieveEulerBelow P data.density z
        let R := ∑ d ∈ (sieveProductBelow P z).divisors.filter (fun d : ℕ => (d : ℝ) < z ^ u),
          |(∑ i ∈ s with d ∣ f i, W i) - A * data.density d|
        let S := ∑ i ∈ s with (f i).Coprime (sieveProductBelow P z), W i
        A * V * (linearSieveLower u - ε) - R ≤ S ∧
          S ≤ A * V * (linearSieveUpper u + ε) + R := by
  filter_upwards [linearSieve_sifted_bounds hL hK hB hε] with z hz
  intro data P hP hsep hmass u hu s f W A hW hA
  let T := (sieveProductBelow P z).divisors.filter (fun d : ℕ => (d : ℝ) < z ^ u)
  have hT : ∀ d ∈ T, d ∣ sieveProductBelow P z :=
    fun _ hd => Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  let V := sieveEulerBelow P data.density z
  have h (U : Finset ℕ) (a : ℝ) (ha : 0 ≤ a) :
      let R := ∑ d ∈ T, |(#{n ∈ U | d ∣ n} : ℝ) - a * data.density d|
      let S := (#{n ∈ U | n.Coprime (sieveProductBelow P z)} : ℝ)
      a * (V * (linearSieveLower u - ε)) - R ≤ S ∧
        S ≤ a * (V * (linearSieveUpper u + ε)) + R := by
    have hb := hz { data with A := U, X := a } P hP ha hsep hmass u hu
    simpa only [T, V, sieveEulerBelow, siftedCountOf, SieveData.rem, SieveData.density, sieveMultiple,
      mul_assoc, mul_comm _ a] using hb
  have hp := Nat.pos_of_ne_zero (sieveProductBelow_squarefree hP z).ne_zero
  simpa only [T, V, mul_assoc] using weighted_sieve_transfer hp hT
    (g := data.density) h s f W A hW hA

end PrimeGapChains
