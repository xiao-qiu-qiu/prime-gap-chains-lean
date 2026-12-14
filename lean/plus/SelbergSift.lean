import SelbergTransfer
import ChenSumsDefs

open Finset Real BoundingSieve
noncomputable section
namespace PrimeGapChains

def inversePhi : ArithmeticFunction ℝ where
  toFun d := (d.totient : ℝ)⁻¹
  map_zero' := by simp

theorem inversePhi_apply (d : ℕ) : inversePhi d = (d.totient : ℝ)⁻¹ := rfl

theorem inversePhi_prime {p : ℕ} (hp : p.Prime) :
    inversePhi p = ((p : ℝ) - 1)⁻¹ := by
  rw [inversePhi_apply, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]

theorem sift_prime_of_dvd {p : ℕ} {w z : ℝ} (hp : p.Prime) (hd : p ∣ siftModulus w z) :
    p ∈ siftPrimes w z := by
  rw [← siftModulus_primeFactors]
  exact Nat.mem_primeFactors.mpr ⟨hp,hd,(siftModulus_squarefree w z).ne_zero⟩

/-- Only the quadratic form of this sieve is used. The sample may be indexed by any type. -/
def phiSieve {w : ℝ} (hw : 2 ≤ w) (z : ℝ) : BoundingSieve where
  support := ∅
  prodPrimes := siftModulus w z
  prodPrimes_squarefree := siftModulus_squarefree w z
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := inversePhi
  nu_mult := by
    refine ⟨by simp [inversePhi_apply], ?_⟩
    intro m n h
    rw [inversePhi_apply, Nat.totient_mul h, Nat.cast_mul, mul_inv,
      inversePhi_apply, inversePhi_apply]
  nu_pos_of_prime := by
    intro p hp _
    rw [inversePhi_apply]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos))
  nu_lt_one_of_prime := by
    intro p hp hd
    have h := hw.trans_lt (mem_siftPrimes.mp (sift_prime_of_dvd hp hd)).2.1
    rw [inversePhi_prime hp]
    exact inv_lt_one_of_one_lt₀ (by linarith)

theorem shortSelbergMass_pos (s : BoundingSieve) {R : ℝ} (hr : 1 ≤ R) :
    0 < shortSelbergMass s R := by
  refine sum_pos (fun d hd => s.selbergTerms_pos
    (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)) ⟨1,mem_filter.mpr ?_⟩
  exact ⟨Nat.mem_divisors.mpr ⟨one_dvd _,s.prodPrimes_ne_zero⟩,by simpa⟩

theorem chen_selberg_transfer {Ω : Type*} {w X M A : ℝ} (hw : 2 ≤ w) (hx : 1 < X)
    (hA : 0 ≤ A) (S : Finset Ω) (f : Ω → ℕ) (W : Ω → ℝ) (v : ℕ → ℝ)
    (hv : v 1 = 1) (hs : ∀ d : ℕ, X ^ (0.1 : ℝ) < d → v d = 0)
    (hb : ∀ d, |v d| ≤ M) :
    A ≤ shortSelbergMass (phiSieve hw (X ^ (0.16129 : ℝ))) (X ^ (0.1 : ℝ)) *
      ((∑ i ∈ S, W i * (∑ d ∈ ((siftModulus w (X ^ (0.16129 : ℝ))).gcd (f i)).divisors,
          v d) ^ 2) + M ^ 2 * chenResidual w X S f W A) := by
  have he := selberg_transfer (phiSieve hw (X ^ (0.16129 : ℝ))) hA S f W v hv hs hb
  have hm := shortSelbergMass_pos (phiSieve hw (X ^ (0.16129 : ℝ)))
    (one_le_rpow hx.le (by norm_num : (0 : ℝ) ≤ 0.1))
  rw [mul_one_div] at he
  rw [mul_comm, ← div_le_iff₀ hm]
  refine he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
  have hp : siftModulus w (X ^ (0.16129 : ℝ)) ∣ siftModulus w (X ^ (0.177419 : ℝ)) := by
    refine prod_dvd_prod_of_subset _ _ (fun p => p) ?_
    intro p h
    obtain ⟨h,hl,hu⟩ := mem_siftPrimes.mp h
    exact mem_siftPrimes.mpr ⟨h,hl,hu.trans_le
      (rpow_le_rpow_of_exponent_le hx.le (by norm_num))⟩
  simp only [phiSieve, inversePhi_apply, multiplesMass, chenResidual, div_eq_mul_inv]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro d hd
  obtain ⟨hd,hR⟩ := mem_filter.mp hd
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors hd).trans hp,(siftModulus_squarefree _ _).ne_zero⟩,hR.trans ?_⟩
  rw [← Real.rpow_mul_natCast (zero_lt_one.trans hx).le]
  exact rpow_le_rpow_of_exponent_le hx.le (by norm_num)

end PrimeGapChains
