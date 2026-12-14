import CollisionSieveSum

open Finset Filter Real
open scoped Classical
noncomputable section
namespace PrimeGapChains

namespace SiftCollision

variable {ι : Type*} [Fintype ι] {X : ℝ} {Q : Finset (ι → ℕ)}

def cost (ι : Type*) [Fintype ι] : ℕ := 2 ^ Fintype.card ι * 2

private theorem tuple_hit (hx : 2 ≤ X)
    (hQ : ∀ g ∈ Q, (∀ i, Squarefree (g i)) ∧ ((∏ i, g i : ℕ) : ℝ) ≤ X)
    {p : ℕ} (hp : p.Prime) :
    (∑ g ∈ Q with p ∣ univ.lcm g, 1 / ((univ.lcm g).totient : ℝ)) ≤
      cost ι / (p : ℝ) * (1 + log X) ^ cost ι := by
  let T := (Icc 1 ⌊X⌋₊).filter (fun q => p ∣ q)
  let G := Q.filter (fun g => p ∣ univ.lcm g)
  have hsq (g : ι → ℕ) (hg : g ∈ G) := (hQ g (mem_filter.mp hg).1).1
  have hmem (g : ι → ℕ) (hg : g ∈ G) : univ.lcm g ∈ T := by
    have hpos (i : ι) (_ : i ∈ univ) := Nat.pos_of_ne_zero (hsq g hg i).ne_zero
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero
      (tuple_lcm_squarefree (fun i _ => hsq g hg i)).ne_zero,
      (tuple_lcm_le_prod hpos).trans (Nat.le_floor (hQ g (mem_filter.mp hg).1).2)⟩,
      (mem_filter.mp hg).2⟩
  refine (group_tuples G T hsq hmem _ (fun q => 1 / (q.totient : ℝ))
    (fun _ _ => by positivity) (fun _ _ => le_rfl)).trans ?_
  have hb : 0 < cost ι := by unfold cost; positivity
  refine le_trans ?_ (reciprocal_hit hx hb hp)
  refine sum_le_sum fun q hq => ?_
  rw [mul_one_div]
  exact totient_term _ (mem_Icc.mp (mem_filter.mp hq).1).1

private theorem fixed_modulus (hx : 2 ≤ X) {w : ℝ} (hw : 0 < w)
    (hQ : ∀ g ∈ Q, (∀ i, Squarefree (g i)) ∧ ((∏ i, g i : ℕ) : ℝ) ≤ X)
    {d : ℕ} (hd : d ≠ 0) (hlarge : ∀ p ∈ d.primeFactors, w < (p : ℝ)) :
    (4 : ℝ) ^ d.primeFactors.card * (∑ g ∈ Q, if d.Coprime (univ.lcm g) then (0 : ℝ)
      else 1 / ((d.totient : ℝ) * (univ.lcm g).totient)) ≤
      8 ^ d.primeFactors.card / (d.totient : ℝ) * (cost ι / w * (1 + log X) ^ cost ι) := by
  let F (g : ι → ℕ) := 1 / ((univ.lcm g).totient : ℝ)
  let U := cost ι / w * (1 + log X) ^ cost ι
  have hlog : 0 ≤ log X := log_nonneg (by linarith)
  have hnon : 0 ≤ U := by unfold U; positivity
  have hinner :
      (∑ g ∈ Q, if d.Coprime (univ.lcm g) then (0 : ℝ) else
        1 / ((d.totient : ℝ) * (univ.lcm g).totient)) ≤
        1 / (d.totient : ℝ) * (2 ^ d.primeFactors.card * U) := by
    calc
      _ ≤ 1 / (d.totient : ℝ) *
          ∑ g ∈ Q, ∑ p ∈ d.primeFactors, if p ∣ univ.lcm g then F g else 0 := by
        rw [mul_sum]
        refine sum_le_sum fun g hg => ?_
        have hnn (p : ℕ) (_ : p ∈ d.primeFactors) :
            0 ≤ if p ∣ univ.lcm g then F g else 0 := by unfold F; split <;> positivity
        split
        · exact mul_nonneg (by positivity) (sum_nonneg hnn)
        · rename_i h
          obtain ⟨p,hp,hpd,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
          have hs := single_le_sum hnn (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd⟩)
          rw [ite_eq_left hpq] at hs
          rw [← one_div_mul_one_div]
          exact mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [sum_comm]
        calc
          _ ≤ ∑ _p ∈ d.primeFactors, U := by
            refine sum_le_sum fun p hp => ?_
            rw [← sum_filter]
            refine (tuple_hit hx hQ (Nat.prime_of_mem_primeFactors hp)).trans ?_
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hw (hlarge p hp).le) (by positivity)
          _ ≤ _ := by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Nat.lt_two_pow_self (n := d.primeFactors.card)).le) hnon
  refine (mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ (4 : ℝ) ^ d.primeFactors.card)).trans_eq ?_
  rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
  unfold U
  ring

theorem collision_finite (hx : 2 ≤ X) {w : ℝ} (hw : 0 < w) {D : Finset ℕ}
    (hD : ∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ X ∧ ∀ p ∈ d.primeFactors, w < (p : ℝ))
    (hQ : ∀ g ∈ Q, (∀ i, Squarefree (g i)) ∧ ((∏ i, g i : ℕ) : ℝ) ≤ X) :
    (∑ d ∈ D, 4 ^ d.primeFactors.card * ∑ g ∈ Q,
      if d.Coprime (univ.lcm g) then (0 : ℝ)
      else 1 / ((d.totient : ℝ) * (univ.lcm g).totient)) ≤
      cost ι * (1 + log X) ^ (16 + cost ι) / w := by
  have hlog : 0 ≤ log X := log_nonneg (by linarith)
  refine (sum_le_sum fun d hd =>
    fixed_modulus hx hw hQ (hD d hd).1.ne_zero (hD d hd).2.2).trans ?_
  rw [← sum_mul]
  have h := reciprocal_totient hx 8 (D := D) (fun d hd => ⟨(hD d hd).1, (hD d hd).2.1⟩)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul] at h
  refine (mul_le_mul_of_nonneg_right h (by positivity :
    0 ≤ cost ι / w * (1 + log X) ^ cost ι)).trans_eq ?_
  rw [pow_add]
  ring

end SiftCollision

open SiftCollision

theorem sift_collision_bound (ι : Type*) [Fintype ι] (A : ℕ) :
    ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ᶠ X : ℝ in atTop,
      ∀ (D : Finset ℕ) (Q : Finset (ι → ℕ)),
        (∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ X ∧ ∀ p ∈ d.primeFactors, log X ^ C < (p : ℝ)) →
        (∀ g ∈ Q, (∀ i, Squarefree (g i)) ∧ ((∏ i, g i : ℕ) : ℝ) ≤ X) →
        (∑ d ∈ D, 4 ^ d.primeFactors.card * ∑ g ∈ Q,
          if d.Coprime (univ.lcm g) then (0 : ℝ) else
            1 / ((d.totient : ℝ) * (univ.lcm g).totient)) ≤ 1 / log X ^ A := by
  let B := 16 + cost ι
  refine ⟨1 + B + A, fun C hC => ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop (cost ι * (2 : ℝ) ^ B)] with X hx hl hb
  intro D Q hD hQ
  have hl₀ := zero_lt_one.trans_le hl
  refine (collision_finite hx (pow_pos hl₀ C) hD hQ).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans ?_ (pow_le_pow_right₀ hl hC)
  rw [pow_add (log X) (1 + B) A, pow_add (log X) 1 B, pow_one]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ cost ι * (2 * log X) ^ B :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (by positivity)

end PrimeGapChains
