import ChenSumsDefs

open Finset Real
noncomputable section
namespace PrimeGapChains.ChenSums

variable {Ω : Type*} {w X : ℝ}

def error (P : ℕ) (D : ℝ) (S : Finset Ω) (f : Ω → ℕ) (W : Ω → ℝ) (A : ℝ) :=
  ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
    |(∑ i ∈ S with d ∣ f i, W i) - A / d.totient|

private theorem modulus_dvd (w : ℝ) (hX : 1 < X) :
    siftModulus w (X ^ (0.16129 : ℝ)) ∣ siftModulus w (X ^ (0.177419 : ℝ)) := by
  apply prod_dvd_prod_of_subset _
  intro p hp
  obtain ⟨h, hl, hr⟩ := mem_siftPrimes.mp hp
  exact mem_siftPrimes.mpr ⟨h, hl, hr.trans (rpow_lt_rpow_of_exponent_lt hX (by norm_num))⟩

private theorem band_coprime {p d : ℕ} (hp : p ∈ chenBand X)
    (hd : d ∣ siftModulus w (X ^ (0.16129 : ℝ))) : p.Coprime d := by
  apply Nat.Coprime.coprime_dvd_right hd
  unfold siftModulus
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  obtain ⟨h, hl, _⟩ := mem_chenBand.mp hp
  obtain ⟨h', _, hr⟩ := mem_siftPrimes.mp hq
  apply (Nat.coprime_primes h h').mpr
  exact (show q < p by exact_mod_cast hr.trans_le hl).ne'

private theorem error_le_weight (a : ℝ) (d : ℕ) :
    |a| ≤ (4 : ℝ) ^ d.primeFactors.card * |a| :=
  le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))

theorem error_first (w : ℝ) (hX : 1 < X) (S : Finset Ω) (f : Ω → ℕ) (W : Ω → ℝ) (A : ℝ) :
    error (siftModulus w (X ^ (0.16129 : ℝ))) (X ^ (0.499999 : ℝ)) S f W A ≤
      chenResidual w X S f W A := by
  unfold error chenResidual
  refine sum_le_sum_of_injOn id Function.injective_id.injOn ?_ (fun d _ => error_le_weight _ d)
    (fun _ _ _ => by positivity)
  rw [image_id]
  intro d hd
  obtain ⟨hd, hlt⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors hd).trans (modulus_dvd w hX),
      (siftModulus_squarefree _ _).ne_zero⟩, hlt.le⟩

/-- In `p*d`, the prime `p` is the unique prime factor in the upper band. -/
theorem error_second (hX : 1 < X) (hw : w < X ^ (0.16129 : ℝ))
    (S : Finset Ω) (f : Ω → ℕ) (W : Ω → ℝ) (A : ℝ) :
    (∑ p ∈ chenBand X,
      error (siftModulus w (X ^ (0.16129 : ℝ))) (X ^ (0.499999 : ℝ) / p)
        (S.filter (fun i => p ∣ f i)) f W (A / p.totient)) ≤ chenResidual w X S f W A := by
  let D (p : ℕ) := (siftModulus w (X ^ (0.16129 : ℝ))).divisors.filter
    (fun d : ℕ => (d : ℝ) < X ^ (0.499999 : ℝ) / p)
  let T := (chenBand X).sigma D
  let mul (v : Σ _ : ℕ, ℕ) := v.1 * v.2
  have hc {p d : ℕ} (hp : p ∈ chenBand X) (hd : d ∈ D p) : p.Coprime d :=
    band_coprime hp (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
  have hi : Set.InjOn mul T := by
    rintro ⟨p,d⟩ hpd ⟨q,e⟩ hqe he
    obtain ⟨hp, _⟩ := mem_sigma.mp hpd
    obtain ⟨hq, he'⟩ := mem_sigma.mp hqe
    have hpe := band_coprime hp (Nat.dvd_of_mem_divisors (mem_filter.mp he').1)
    have hdiv : p ∣ q * e := (show p * d = q * e from he) ▸ dvd_mul_right p d
    have h := (mem_chenBand.mp hp).1
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq h (mem_chenBand.mp hq).1).mp
      (hpe.dvd_mul_right.mp hdiv)
    subst q
    have hde : d = e := Nat.eq_of_mul_eq_mul_left h.pos he
    rw [hde]
  unfold error chenResidual
  rw [sum_sigma']
  refine sum_le_sum_of_injOn mul hi ?_ ?_ (fun _ _ _ => by positivity)
  · intro n hn
    obtain ⟨⟨p,d⟩, hpd, rfl⟩ := mem_image.mp hn
    obtain ⟨hp, hd⟩ := mem_sigma.mp hpd
    obtain ⟨h, hl, hr⟩ := mem_chenBand.mp hp
    have hp' := mem_siftPrimes.mpr ⟨h, hw.trans_le hl, hr⟩
    have hdiv : p ∣ siftModulus w (X ^ (0.177419 : ℝ)) := dvd_prod_of_mem _ hp'
    have hd' := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(hc hp hd).mul_dvd_of_dvd_of_dvd hdiv (hd'.trans (modulus_dvd w hX)),
      (siftModulus_squarefree _ _).ne_zero⟩, ?_⟩
    change ((p * d : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul, mul_comm]
    exact ((lt_div_iff₀ (Nat.cast_pos.mpr h.pos)).mp (mem_filter.mp hd).2).le
  · rintro ⟨p,d⟩ hpd
    obtain ⟨hp, hd⟩ := mem_sigma.mp hpd
    have h := hc hp hd
    have hf : (S.filter (fun i => p ∣ f i)).filter (fun i => d ∣ f i) =
        S.filter (fun i => p * d ∣ f i) := by
      rw [filter_filter]
      exact filter_congr (fun i _ => ⟨fun hi => h.mul_dvd_of_dvd_of_dvd hi.1 hi.2,
        fun hi => ⟨(dvd_mul_right p d).trans hi, (dvd_mul_left d p).trans hi⟩⟩)
    dsimp only [mul]
    rw [hf, div_div, Nat.totient_mul h, Nat.cast_mul]
    exact error_le_weight _ _

theorem score_sum (w X : ℝ) (S : Finset Ω) (f : Ω → ℕ) (W : Ω → ℝ) :
    (∑ i ∈ S, W i * chenScore w X (f i)) =
    (∑ i ∈ S with (f i).Coprime (siftModulus w (X ^ (0.16129 : ℝ))), W i) -
      (∑ p ∈ chenBand X, ∑ i ∈ S.filter (fun i => p ∣ f i)
          with (f i).Coprime (siftModulus w (X ^ (0.16129 : ℝ))), W i) / 2 := by
  simp only [filter_filter, sum_filter]
  rw [sum_comm (s := chenBand X), sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : (f i).Coprime (siftModulus w (X ^ (0.16129 : ℝ)))
  · rw [chenScore, ite_eq_left hi, ite_eq_left hi]
    simp_rw [and_iff_left hi]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    ring
  · simp [chenScore, hi]

end PrimeGapChains.ChenSums
