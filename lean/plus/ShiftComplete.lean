import ShiftApproximation
import ShiftBudget
import ShiftCenter

open Filter Finset Real
open scoped Classical
noncomputable section
namespace PrimeGapChains
open ShiftModel

theorem sift_shift_estimate : SiftShiftEstimate := by
  intro ι _ A H M hH hM
  obtain ⟨L,C₀,hbudget⟩ := sift_loss_budget (Option ι) (A + 9) hH
  refine ⟨max 2 C₀,fun C hC => ?_⟩
  obtain ⟨hc,hC₀⟩ := max_le_iff.mp hC
  filter_upwards [hbudget C hC₀,pre_sieve_expansion L C,eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_ge_atTop 1,tendsto_log_atTop.eventually_ge_atTop H,
    tendsto_log_atTop.eventually_ge_atTop (257 * M)] with X hbudget' hpre hx hl hHl hMl
  intro a b u G ha hb hab hu hub hs hG
  obtain ⟨E,v,J,hJ,hE,he⟩ := hpre
  have hX : 0 < X := by linarith
  have hx₁ : 1 ≤ X := by linarith
  have hw : H * log X ≤ log X ^ C := by
    refine (mul_le_mul_of_nonneg_right hHl (zero_le_one.trans hl)).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ hl hc
  let w := log X ^ C
  let D := (siftModulus w (X ^ (0.177419 : ℝ))).divisors.filter
    fun d : ℕ => (d : ℝ) ≤ X ^ (0.499999 : ℝ)
  have hP := siftModulus_squarefree w (X ^ (0.177419 : ℝ))
  have h1 : 1 ∈ D := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hP.ne_zero⟩,by
      rw [Nat.cast_one]
      exact one_le_rpow hx₁ (by norm_num)⟩
  have hD (d : ℕ) (hd : d ∈ D) :
      Squarefree d ∧ (d : ℝ) ≤ X ^ (0.499999 : ℝ) ∧ ∀ p ∈ d.primeFactors, w < (p : ℝ) := by
    obtain ⟨hd,hle⟩ := mem_filter.mp hd
    have hd' := Nat.dvd_of_mem_divisors hd
    refine ⟨Squarefree.squarefree_of_dvd hd' hP,hle,?_⟩
    intro p hp
    have hm := Nat.primeFactors_mono hd' hP.ne_zero hp
    rw [siftModulus_primeFactors] at hm
    exact (mem_siftPrimes.mp hm).2.1
  have hDX (d : ℕ) (hd : d ∈ D) : Squarefree d ∧ (d : ℝ) ≤ X := by
    obtain ⟨hd,hle,_⟩ := hD d hd
    have hcut : X ^ (0.499999 : ℝ) ≤ X := by
      simpa using rpow_le_rpow_of_exponent_le hx₁ (by norm_num : (0.499999 : ℝ) ≤ 1)
    exact ⟨hd,hle.trans hcut⟩
  let Q := tuples ι X E
  have hq := tuple_support (ι := ι) (E := E) hX fun e he =>
    ⟨(hE e he).1,(hE e he).2.1⟩
  have htotal := hbudget' D Q (extendTuple u b) a b J ha hJ hD hq
  let B := model X a b u G E v
  let F := divisorSum X G u
  refine (center_bound (B := B) (a := a) (b := b) (F := F) (w := w) hx h1 hDX).trans ?_
  refine le_trans ?_ (center_absorb A hl hM hMl)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left htotal hM.le)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd,_,hdp⟩ := hD d hd
  have h := shift_approximation (v := v) hx hl (ha.trans hw) (hb.trans hw) hab
    (fun i => (hu i).trans hw) hub hs hG
    (fun e hen => ⟨(hE e hen).1,(hE e hen).2.2⟩) he hd hdp
  rw [mul_left_comm (1 / X),mul_left_comm M]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end PrimeGapChains
