import SiftTransfer
import SiftTruncate
import AnalyticNumberTheory.SieveMethods.LinearSieveQuantitative
import AnalyticNumberTheory.SieveMethods.ShiftedPrimeDensity

/-! The dimension-one linear sieve for an interval of odd primes and real weights.
The upper logarithmic discrepancy is fixed, while the allowed lower discrepancy
absorbs the loss at the moving left endpoint. -/

open Filter Finset Real AnalyticNumberTheory.SieveMethods
noncomputable section
namespace PrimeGapChains

private theorem siftPrimes_filter {w : ℝ} (hw : 2 ≤ w) (z : ℝ) :
    siftPrimes w z = (shiftedSievePrimes 2 z).filter (fun p : ℕ => w < p) := by
  ext p
  constructor
  · intro hp
    obtain ⟨h, hl, hr⟩ := mem_siftPrimes.mp hp
    exact mem_filter.mpr ⟨mem_shiftedSievePrimes.mpr ⟨h, hr, siftPrimes_coprime_two hw hp⟩, hl⟩
  · intro hp
    obtain ⟨hp, hl⟩ := mem_filter.mp hp
    obtain ⟨h, hr, _⟩ := mem_shiftedSievePrimes.mp hp
    exact mem_siftPrimes.mpr ⟨h, hl, hr⟩

private theorem sift_density_identity {w z : ℝ} (hw : 2 ≤ w) (U : Finset ℕ) (a : ℝ) :
    sieveEulerBelow (siftPrimes w z)
      (shiftedPrimeSieveData U a 2 even_two).density z = siftEuler w z := by
  unfold sieveEulerBelow siftEuler
  rw [filter_true_of_mem (fun _ hp => (mem_siftPrimes.mp hp).2.2)]
  refine prod_congr rfl fun p hp => ?_
  have h := (mem_siftPrimes.mp hp).1
  rw [shiftedPrime_density U a even_two h.ne_zero (siftPrimes_coprime_two hw hp),
    Nat.totient_prime h, Nat.cast_sub h.one_lt.le, Nat.cast_one]

private theorem sift_remainder_identity {w z : ℝ} (hw : 2 ≤ w) (U : Finset ℕ) (a y : ℝ) :
    (∑ d ∈ (sieveProductBelow (siftPrimes w z) z).divisors.filter (fun d : ℕ => (d : ℝ) < y),
      |(shiftedPrimeSieveData U a 2 even_two).rem d|) =
    ∑ d ∈ (siftModulus w z).divisors.filter (fun d : ℕ => (d : ℝ) < y),
      |(#{n ∈ U | d ∣ n} : ℝ) - a * (1 / d.totient)| := by
  unfold sieveProductBelow sievePrimesBelow
  rw [filter_true_of_mem (fun _ hp => (mem_siftPrimes.mp hp).2.2)]
  refine sum_congr rfl fun d hd => ?_
  have hdvd := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  have hd₀ := ne_zero_of_dvd_ne_zero (siftModulus_squarefree w z).ne_zero hdvd
  have hc := (siftModulus_coprime_two hw z).coprime_dvd_left hdvd
  rw [SieveData.rem, shiftedPrime_density U a even_two hd₀ hc, mul_comm]
  rfl

private theorem sift_log_loss {w K b : ℝ} (hw : 2 ≤ w) (hK : 0 ≤ K) (hb : log w ≤ b) :
    K + log w ≤ (K / log 2 + 1) * b := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hwb := (log_le_log (by norm_num : (0 : ℝ) < 2) hw).trans hb
  rw [add_mul, one_mul]
  refine add_le_add ?_ hb
  exact (div_mul_cancel₀ K h₂.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hwb (div_nonneg hK h₂.le))

/-- The cutoff and the level are strict. The main-term mass may be prescribed
independently of the weights, and the bound is uniform in all the arithmetic data. -/
theorem chen_sifted_bounds {Ω : Type*} {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ w z u : ℝ, 2 ≤ w → log w ≤ log y / (log (log y)) ^ 5 →
      2 ≤ z → 1 ≤ u → z ^ u ≤ y →
      ∀ (s : Finset Ω) (f : Ω → ℕ) (W : Ω → ℝ) (A : ℝ),
        (∀ i ∈ s, 0 ≤ W i) → 0 ≤ A →
        let R := ∑ d ∈ (siftModulus w z).divisors.filter (fun d : ℕ => (d : ℝ) < y),
          |(∑ i ∈ s with d ∣ f i, W i) - A / d.totient|
        let S := ∑ i ∈ s with (f i).Coprime (siftModulus w z), W i
        A * siftEuler w z * (linearSieveLower u - ε) - R ≤ S ∧
          S ≤ A * siftEuler w z * (linearSieveUpper u + ε) + R := by
  obtain ⟨K, hK, hmass⟩ := shiftedPrime_log_mass even_two (by norm_num)
  have hD : 0 ≤ K / log 2 + 1 := by positivity
  obtain ⟨c, _, hquant⟩ := linearSieve_quantitative_bounds hK (by norm_num : (0 : ℝ) < 2) hD
  filter_upwards [hquant, sift_error_eventually c hε] with y hq he
  intro w z u hw hw' hz hu huy s f W A hW hA
  obtain ⟨hzy, hl, hh⟩ := sift_profile_compare hz hu huy
  let T := (siftModulus w z).divisors.filter (fun d : ℕ => (d : ℝ) < y)
  have hT : ∀ d ∈ T, d ∣ siftModulus w z :=
    fun _ hd => Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  have hb (U : Finset ℕ) (a : ℝ) (ha : 0 ≤ a) :
      let R := ∑ d ∈ T, |(#{n ∈ U | d ∣ n} : ℝ) - a * (1 / d.totient)|
      let S := (#{n ∈ U | n.Coprime (siftModulus w z)} : ℝ)
      a * (siftEuler w z * (linearSieveLower u - ε)) - R ≤ S ∧
        S ≤ a * (siftEuler w z * (linearSieveUpper u + ε)) + R := by
    let data := shiftedPrimeSieveData U a 2 even_two
    have hg (p : ℕ) (hp : p ∈ shiftedSievePrimes 2 z) :
        0 ≤ data.density p * log p := by
      have h := (mem_shiftedSievePrimes.mp hp).1
      exact mul_nonneg (data.density_nonneg_of_prime h)
        (log_nonneg (by exact_mod_cast h.one_lt.le))
    have hlog : SieveLogMassBounds (siftPrimes w z) data.density 2 z (K + log w) K := by
      rw [siftPrimes_filter hw]
      exact sift_truncated_log_mass hw hK hg (hmass U a z)
    have hsep : ∀ p ∈ siftPrimes w z, data.density p ≤ 1 - 1 / (2 : ℝ) := by
      rw [siftPrimes_filter hw]
      exact fun p hp => shiftedPrime_separation U a even_two p (mem_filter.mp hp).1
    have hL : 0 ≤ K + log w := add_nonneg hK (log_nonneg (by linarith))
    have hLy := sift_log_loss hw hK hw'
    rw [← mul_div_assoc] at hLy
    have hb' := hq data (siftPrimes w z) (fun _ hp => (mem_siftPrimes.mp hp).1)
      ha hsep hL hLy hz hzy hlog
    dsimp only [data] at hb'
    rw [sift_density_identity hw, sift_remainder_identity hw] at hb'
    unfold sieveProductBelow sievePrimesBelow at hb'
    rw [filter_true_of_mem (fun _ hp => (mem_siftPrimes.mp hp).2.2)] at hb'
    have hpos := mul_nonneg ha (siftEuler_pos hw z).le
    dsimp only
    rw [← mul_assoc, ← mul_assoc]
    exact ⟨(sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub hl he) hpos) le_rfl).trans
      hb'.1, hb'.2.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hh he) hpos) le_rfl)⟩
  have h := weighted_sieve_transfer (Nat.pos_of_ne_zero (siftModulus_squarefree w z).ne_zero)
    hT (g := fun d => 1 / d.totient) hb s f W A hW hA
  simpa only [T, mul_one_div, mul_assoc] using h

end PrimeGapChains
