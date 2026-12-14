import SelbergFloor

open Finset BoundingSieve
noncomputable section
namespace PrimeGapChains

theorem squarefree_count_bound {q : ℕ} (hq : Squarefree q) :
    q.divisors.card ≤ 2 ^ q.primeFactors.card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn Nat.primeFactors
    (fun d hd => mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hq.ne_zero)) ?_
  intro d hd e he h
  have h₁ := Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd) hq
  have h₂ := Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors he) hq
  exact (Nat.prod_primeFactors_of_squarefree h₁).symm.trans
    (by rw [h, Nat.prod_primeFactors_of_squarefree h₂])

theorem selberg_square_divisors (n : ℕ) (w : ℕ → ℝ) :
    ∑ d ∈ n.divisors, lambdaSquared w d = (∑ d ∈ n.divisors, w d) ^ 2 := by
  unfold lambdaSquared
  calc
    _ = ∑ d ∈ n.divisors, ∑ a ∈ n.divisors, ∑ b ∈ n.divisors,
        if d = a.lcm b then w a * w b else 0 := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hd
      have h (a b : ℕ) : (a ∣ d ∧ b ∣ d ∧ d = a.lcm b) ↔ d = a.lcm b :=
        ⟨fun h => h.2.2,fun he => he.symm ▸ ⟨Nat.dvd_lcm_left _ _,Nat.dvd_lcm_right _ _,rfl⟩⟩
      simp_rw [← Nat.divisors_filter_dvd_of_dvd hn hd, sum_filter, ite_sum_zero,
        ← ite_and, h]
    _ = _ := by
      rw [sum_comm, sq, sum_mul]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun b hb => ?_
      have hl := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
      exact sum_ite_eq_of_mem' _ _ _ (Nat.mem_divisors.mpr ⟨hl,(Nat.mem_divisors.mp ha).2⟩)

theorem selberg_square_bound {q : ℕ} (hq : Squarefree q) {w : ℕ → ℝ} {M : ℝ}
    (hb : ∀ d : ℕ, |w d| ≤ M) :
    |lambdaSquared w q| ≤ M ^ 2 * 4 ^ q.primeFactors.card := by
  unfold lambdaSquared
  calc
    _ ≤ ∑ _a ∈ q.divisors, ∑ _b ∈ q.divisors, M ^ 2 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_))
      split
      · rw [abs_mul,sq]
        exact mul_le_mul (hb a) (hb b) (abs_nonneg _) ((abs_nonneg _).trans (hb a))
      · rw [abs_zero]
        exact sq_nonneg _
    _ = M ^ 2 * (q.divisors.card : ℝ) ^ 2 := by simp only [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have h : (q.divisors.card : ℝ) ≤ 2 ^ q.primeFactors.card := by
        exact_mod_cast squarefree_count_bound hq
      have h' := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
      rwa [pow_right_comm,show (2 : ℝ)^2 = 4 by norm_num] at h'

theorem selberg_square_support {q : ℕ} {w : ℕ → ℝ} {R : ℝ}
    (hs : ∀ d : ℕ, R < d → w d = 0) (hq : R ^ 2 < q) : lambdaSquared w q = 0 := by
  refine sum_eq_zero fun a had => sum_eq_zero fun b hbd => ?_
  split
  next he =>
    by_cases ha : R < a
    · rw [hs a ha,zero_mul]
    by_cases hb : R < b
    · rw [hs b hb,mul_zero]
    have hl : q ≤ a*b := he.le.trans
      (Nat.lcm_le_mul (Nat.pos_of_mem_divisors had) (Nat.pos_of_mem_divisors hbd))
    exact False.elim (not_le.mpr hq (by
      rw [sq]
      exact (Nat.cast_le.mpr hl).trans (by
        rw [Nat.cast_mul]
        exact mul_le_mul (le_of_not_gt ha) (le_of_not_gt hb) (Nat.cast_nonneg _)
          ((Nat.cast_nonneg _).trans (le_of_not_gt ha)))))
  next => rfl

variable {Ω : Type*}

def multiplesMass (S : Finset Ω) (f : Ω → ℕ) (W : Ω → ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ S with d ∣ f i, W i

theorem selberg_square_average (P : ℕ) (hP : P ≠ 0)
    (S : Finset Ω) (f : Ω → ℕ) (W : Ω → ℝ) (w : ℕ → ℝ) :
    ∑ d ∈ P.divisors, lambdaSquared w d * multiplesMass S f W d =
      ∑ i ∈ S, W i * (∑ d ∈ (P.gcd (f i)).divisors, w d) ^ 2 := by
  simp only [multiplesMass, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← selberg_square_divisors, ← sum_filter, mul_sum]
  have he : P.divisors.filter (· ∣ f i) = (P.gcd (f i)).divisors := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff,hP]
  rw [he]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem selberg_transfer (s : BoundingSieve) {R M A : ℝ} (hA : 0 ≤ A)
    (S : Finset Ω) (f : Ω → ℕ) (W : Ω → ℝ) (w : ℕ → ℝ)
    (hw : w 1 = 1) (hs : ∀ d : ℕ, R < d → w d = 0) (hb : ∀ d, |w d| ≤ M) :
    A * (1 / shortSelbergMass s R) ≤
      (∑ i ∈ S, W i * (∑ d ∈ (s.prodPrimes.gcd (f i)).divisors, w d) ^ 2) +
        M ^ 2 * ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ R ^ 2),
          4 ^ d.primeFactors.card * |multiplesMass S f W d - A * s.nu d| := by
  refine (mul_le_mul_of_nonneg_left (selberg_floor s w R hw hs) hA).trans ?_
  rw [← selberg_square_average s.prodPrimes s.prodPrimes_ne_zero, mainSum,
    mul_sum, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  by_cases h : (d : ℝ) ≤ R ^ 2
  · rw [ite_eq_left h]
    have hL := selberg_square_bound (s.squarefree_of_mem_divisors_prodPrimes hd) hb
    have he := neg_le_abs (lambdaSquared w d * (multiplesMass S f W d - A * s.nu d))
    rw [abs_mul] at he
    linarith only [he.trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))]
  · rw [ite_eq_right h, selberg_square_support hs (lt_of_not_ge h)]
    simp

end PrimeGapChains
