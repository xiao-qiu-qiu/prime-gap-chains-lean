import TripleRemainder

open Finset Filter Function MeasureTheory
open scoped Classical Topology
noncomputable section
namespace PrimeGapChains.TripleSieve

variable {J κ : Type*} [Fintype J] [DecidableEq J] [Fintype κ] (T : TripleSieve)
    {color : J → κ} {G : J → ℝ → ℝ} {b : J → ℝ} {d : J → ℕ}
    {B : ℝ → κ → Finset ℕ} {ξ : κ → ℝ}

set_option maxRecDepth 4000 in
/-- Upper bound for the three-prime contribution with an unmarked two-variable
sieve majorant. Both auxiliary shifts are distinct and absent from the slots. -/
theorem restrictedSquare_bound (hB : Regions B ξ) (hG : TensorData G b) (hb : ∀ i, 0 < b i)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ t, 0 < t → deriv (G i) t * deriv (G j) t = 0)
    (hs : 2 * (∑ i, (d i : ℝ) * b i) < 0.0000005)
    (c : (J → ℕ) → ℝ) (k : κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop,
      dyadicMean X (T.restrictedSquare color (B X) G d c k X) ≤
        46 * 0.096 ^ 3 / 6 * (coeffMass (fun i => ξ (color i) * energy (G i)) d c * ξ k ^ 2) + η := by
  let A := coeffMass (fun i => ξ (color i) * energy (G i)) d c * ξ k ^ 2
  have hA : 0 ≤ A := by
    refine mul_nonneg (sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (boxMass_nonneg ?_ n))
      (sq_nonneg _)
    intro i
    exact mul_nonneg (hB.pos _).le (integral_nonneg fun _ => sq_nonneg _)
  have he := T.restrictedSquare_error hB hG hb hs color c k
  have h := T.tendsto_square (d := d) hB hG hb horth (by linarith) c k
  have ht := he.add (h.const_mul (0.096 ^ 3 / 6))
  rw [zero_add] at ht
  have hlim : 0.096 ^ 3 / 6 * (A * T.mass) < 46 * 0.096 ^ 3 / 6 * A + η := by
    linarith [mul_le_mul_of_nonneg_left T.mass_lt.le hA]
  filter_upwards [eventually_gt_atTop 0, eventually_tripleDensity_le,
    ht.eventually (gt_mem_nhds hlim)] with X hx hd hv
  have hpos : 0 ≤ dyadicMean X (T.square color (B X) G d c k X) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  apply le_trans _ hv.le
  linarith [mul_le_mul_of_nonneg_right hd hpos]

end PrimeGapChains.TripleSieve
