import TripleDensity

open Finset Real
open scoped Classical
noncomputable section
namespace PrimeGapChains

private theorem residue_extra {q M : ℕ} (hq : 0 < q) (hM : 0 < M) (hc : q.Coprime M)
    (I J r a : ℕ) :
    |(#{z ∈ Ioc I J | z ≡ r [MOD q] ∧ M ∣ z + a} : ℝ) -
      (M : ℝ)⁻¹ * (#{z ∈ Ioc I J | z ≡ r [MOD q]} : ℝ)| ≤ 2 := by
  let s := M * a - a
  have hs : M ∣ s + a := by
    rw [show s + a = M * a from Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hM)]
    exact dvd_mul_right _ _
  obtain ⟨v,hv,hw⟩ := Nat.chineseRemainder hc r s
  have he (z : ℕ) : z ≡ r [MOD q] ∧ M ∣ z + a ↔ z ≡ v [MOD q*M] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
    have hvs : M ∣ v + a := ((hw.add_right a).dvd_iff dvd_rfl).mpr hs
    exact ⟨fun h => ⟨h.1.trans hv.symm, Nat.ModEq.add_right_cancel' a
      (h.2.modEq_zero_nat.trans hvs.modEq_zero_nat.symm)⟩,
      fun h => ⟨h.1.trans hv, ((h.2.add_right a).dvd_iff dvd_rfl).mpr hvs⟩⟩
  simp_rw [he]
  refine (abs_sub_le _ (((J - I : ℕ) : ℝ) / ((q*M : ℕ) : ℝ)) _).trans ?_
  rw [show (2:ℝ) = 1+1 by norm_num]
  apply add_le_add (ResidueCount.Ioc_modEq (Nat.mul_pos hq hM) I J v).le
  rw [Nat.cast_mul, show ((J-I : ℕ) : ℝ) / ((q : ℝ)*M) =
    (M : ℝ)⁻¹ * (((J-I : ℕ) : ℝ) / q) by ring, ← mul_sub,abs_mul,abs_of_nonneg (by positivity)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast hM))).trans
  rw [abs_sub_comm]
  exact (ResidueCount.Ioc_modEq hq I J r).le

variable {ι : Type*} [Fintype ι]

private theorem triple_coprime {X : ℝ} {S : Finset ℕ} (hS : S ∈ triples X)
    {d : ι → ℕ} (hd : ∀ i, 0 < d i) (hsmall : ∀ i, (d i : ℝ) < X ^ (0.16129 : ℝ)) :
    (univ.lcm d).Coprime (∏ p ∈ S,p) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨hp',hy,_⟩ := mem_chenBand.mp ((mem_powersetCard.mp hS).1 hp)
  rw [Nat.coprime_comm, hp'.coprime_iff_not_dvd]
  intro h
  obtain ⟨i,_,hi⟩ := (prime_dvd_tuple_lcm_iff hp').mp h
  exact (hsmall i).not_ge (hy.trans (Nat.cast_le.mpr (Nat.le_of_dvd (hd i) hi)))

theorem triple_CRT {X : ℝ} (b : ι → ℕ) (a : ℕ) {d : ι → ℕ}
    (hd : ∀ i, 0 < d i) (hsmall : ∀ i, (d i : ℝ) < X ^ (0.16129 : ℝ)) :
    |∑ z ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, (if DivisorSystem univ d b z then
      tripleCount X (z+a) - tripleDensity X else 0)| ≤ 2 * (triples X).card := by
  let D := Ioc ⌊X⌋₊ ⌊2*X⌋₊
  let A := D.filter (DivisorSystem univ d b)
  have he (S : Finset ℕ) (hS : S ∈ triples X) :
      |(#{z ∈ A | (∏ p ∈ S,p) ∣ z + a} : ℝ) - ((∏ p ∈ S,p : ℕ) : ℝ)⁻¹ * A.card| ≤ 2 := by
    rcases divisorSystem_empty_or_class univ d b with he|⟨r,hr⟩
    · have hA : A = ∅ := by ext z; simp [A, he]
      simp [hA]
    · have hA : A = D.filter (fun z => z ≡ r [MOD univ.lcm d]) :=
        filter_congr fun z _ => hr z
      have hq : 0 < univ.lcm d :=
        Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (hd i).ne')
      have hM : 0 < ∏ p ∈ S, p := prod_pos fun p hp =>
        (mem_chenBand.mp ((mem_powersetCard.mp hS).1 hp)).1.pos
      rw [hA, filter_filter]
      exact residue_extra hq hM (triple_coprime hS hd hsmall) _ _ _ a
  rw [← sum_filter]
  change |∑ z ∈ A, (tripleCount X (z+a) - tripleDensity X)| ≤ _
  have hcount (z : ℕ) :
      tripleCount X (z+a) = ∑ S ∈ triples X, if (∏ p ∈ S,p) ∣ z+a then (1:ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, tripleCount]
  simp_rw [hcount, tripleDensity, ← sum_sub_distrib]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g := fun _ => (2 : ℝ)) ?_).trans_eq ?_
  · intro S hS
    rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_one, mul_comm (A.card : ℝ)]
    exact he S hS
  · rw [sum_const,nsmul_eq_mul,mul_comm]

end PrimeGapChains
