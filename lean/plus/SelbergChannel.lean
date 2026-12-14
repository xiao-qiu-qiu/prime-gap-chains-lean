import PairSample
import SelbergSift

open Finset Real ArithmeticFunction
open scoped Classical
noncomputable section
namespace PrimeGapChains

def sieveChannel (F : ℝ → ℝ) (X : ℝ) (d : ℕ) :=
  (moebius d : ℝ) * F (Real.log d / Real.log X)

theorem sieveChannel_one {F : ℝ → ℝ} (h0 : F 0 = 1) (X : ℝ) :
    sieveChannel F X 1 = 1 := by
  simp [sieveChannel,h0]

theorem sieveChannel_bound {F : ℝ → ℝ} {M : ℝ} (hb : ∀ x, |F x| ≤ M) (X : ℝ) (d : ℕ) :
    |sieveChannel F X d| ≤ M := by
  rw [sieveChannel,abs_mul]
  have h : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
  exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (hb _)

theorem sieveChannel_support {F : ℝ → ℝ} {X : ℝ} (hx : 1 < X)
    (hv : ∀ t, 0.1 ≤ t → F t = 0) (d : ℕ) (hd : X ^ (0.1 : ℝ) < d) :
    sieveChannel F X d = 0 := by
  have h := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hx) _) hd
  rw [log_rpow (zero_lt_one.trans hx)] at h
  rw [sieveChannel,hv _ ((le_div_iff₀ (log_pos hx)).mpr h.le),mul_zero]

theorem sieveChannel_eq {F : ℝ → ℝ} {w X : ℝ} {n a : ℕ}
    (hx : 1 < X) (hn : 0 < n) (hs : preSieved w (n + a))
    (hv : ∀ t, 0.1 ≤ t → F t = 0) :
    ∑ d ∈ ((siftModulus w (X ^ (0.16129 : ℝ))).gcd (n + a)).divisors,
      sieveChannel F X d = channelSum X F n a := by
  have hm : n + a ≠ 0 := by omega
  have hP := (siftModulus_squarefree w (X ^ (0.16129 : ℝ))).ne_zero
  refine sum_subset (fun d hd => Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right _ _),hm⟩) ?_
  intro d hd hnot
  change sieveChannel F X d = 0
  by_cases he : X ^ (0.1 : ℝ) < d
  · exact sieveChannel_support hx hv d he
  by_cases hsq : Squarefree d
  · exfalso
    apply hnot
    refine Nat.mem_divisors.mpr ⟨Nat.dvd_gcd ?_ (Nat.dvd_of_mem_divisors hd),by simp [hP]⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine (Nat.prod_primeFactors_dvd_iff hP).mpr ?_
    rw [siftModulus_primeFactors]
    intro p hp
    have hle := Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) (Nat.dvd_of_mem_primeFactors hp)
    exact mem_siftPrimes.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      hs p (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hm hp),
      ((Nat.cast_le.mpr hle).trans (le_of_not_gt he)).trans_lt
        (rpow_lt_rpow_of_exponent_lt hx (by norm_num))⟩
  simp [sieveChannel,moebius_eq_zero_of_not_squarefree hsq]

private theorem sum_le_of_same_mem {ι : Type*} {S T : Finset ι} {f g : ι → ℝ}
    (h : ∀ x, x ∈ S ↔ x ∈ T) (he : ∀ x, f x ≤ g x) :
    ∑ x ∈ S, f x ≤ ∑ x ∈ T, g x := by
  rw [Finset.ext h]
  exact sum_le_sum fun x _ => he x

theorem pair_channel_bound {J κ : Type*} [Fintype J] [DecidableEq J]
    (color : J → κ) (B : κ → Finset ℕ) (G : J → ℝ → ℝ) (d : J → ℕ)
    (c : (J → ℕ) → ℝ) (k : κ) {F : ℝ → ℝ} {w X : ℝ} (hx : 1 < X)
    (hv : ∀ t, 0.1 ≤ t → F t = 0) :
    ∑ x ∈ pairSample X (B k), pairWeight color B G d c w X x *
        (∑ l ∈ ((siftModulus w (X ^ (0.16129 : ℝ))).gcd (pairValue x)).divisors,
          sieveChannel F X l) ^ 2 ≤
    dyadicMean X (markedSquare color B G d c (fun _ : Bool => k)
      (fun _ : Unit => true) (some false) F X) := by
  have hxp := zero_lt_one.trans hx
  rw [pairSample,sum_product,dyadicMean,mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn₀ : 0 < n := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
  rw [markedSquare,mul_sum]
  refine sum_le_of_same_mem (fun v => by simp only [mem_filter,Fintype.mem_piFinset,
    Function.comp_apply]) fun v => ?_
  simp only [pairWeight,Option.map_some,Fintype.prod_unique]
  by_cases h : preSieved w (pairValue (n,v))
  · rw [ite_eq_left h]
    change preSieved w (n + v true) at h
    simp only [pairValue,sieveChannel_eq hx hn₀ h hv]
    exact le_of_eq (by ring)
  · rw [ite_eq_right h,zero_mul]
    have hm : 0 ≤ primeMark (some (v false)) n := by
      simp only [primeMark]
      split <;> norm_num
    positivity

end PrimeGapChains
