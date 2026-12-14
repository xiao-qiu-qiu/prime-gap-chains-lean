import SelbergCompare
import RoughSift

open Filter Real
open scoped Topology
noncomputable section
namespace PrimeGapChains

def sieveConstant := (0.1 / 0.16129) * exp (-eulerMascheroniConstant)

theorem sieveConstant_pos : 0 < sieveConstant := by
  unfold sieveConstant
  positivity

theorem short_sift_bound (C : ℕ) (hC : 2 ≤ C) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ hw : 2 ≤ log X ^ C,
      shortSelbergMass (phiSieve hw (X ^ (0.16129 : ℝ))) (X ^ (0.1 : ℝ)) *
        siftEuler (log X ^ C) (X ^ (0.16129 : ℝ)) ≤ sieveConstant + η := by
  have ht := (selberg_factor_limit C hC).mul_const (sieveConstant + η / 2)
  rw [one_mul] at ht
  filter_upwards [eventually_gt_atTop 1, eventually_logpow_ge C hC,
    rough_sift_bound C hC (half_pos hη),
    ht.eventually (ge_mem_nhds (by linarith : sieveConstant + η / 2 < sieveConstant + η))]
    with X hx hw hr he
  intro h
  have hR : X ^ (0.1 : ℝ) ≤ X := by
    simpa using rpow_le_rpow_of_exponent_le hx.le (by norm_num : (0.1 : ℝ) ≤ 1)
  refine (mul_le_mul_of_nonneg_right (shortSelbergMass_le hw hR)
    (siftEuler_pos h (X ^ (0.16129 : ℝ))).le).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hr (exp_pos _).le).trans he

end PrimeGapChains
