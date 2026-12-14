import PairSample
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace PrimeGapChains

/-- Pair sets differing by one fixed prime. Only the last layer can fail to cancel. -/
private theorem pre_sieve_alternating (P : Finset ℕ) {J : ℕ} (hJ : 0 < J) :
    |(if P = ∅ then (1 : ℝ) else 0) -
      (∑ s ∈ P.powerset, if s.card < J then (-1 : ℝ) ^ s.card else 0)| ≤
      ∑ s ∈ P.powerset, if s.card = J then (1 : ℝ) else 0 := by
  induction P using Finset.induction_on with
  | empty => simp [hJ]
  | @insert p P hp _ =>
    rw [ite_eq_right (insert_nonempty p P).ne_empty,zero_sub,abs_neg,
      sum_powerset_insert hp, sum_powerset_insert hp, ← sum_add_distrib, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
    have hn : p ∉ s := fun h => hp (mem_powerset.mp hs h)
    rw [card_insert_of_notMem hn,pow_succ]
    by_cases h : s.card + 1 < J
    · simp [h,show s.card < J by omega,show s.card ≠ J by omega,h.ne]
    by_cases h' : s.card < J
    · simp [h',h'.ne,show s.card + 1 = J by omega,abs_pow]
    simp only [ite_eq_right h,ite_eq_right h',zero_add,abs_zero]
    split_ifs <;> norm_num

private theorem pre_sieve_finite {w : ℝ} (hw : 1 ≤ w) {J : ℕ} (hJ : 0 < J) :
    ∃ (E : Finset ℕ) (v : ℕ → ℝ),
      (∀ e ∈ E, Squarefree e ∧ (e : ℝ) ≤ w ^ J ∧
        (∀ p : ℕ, p ∈ e.primeFactors → (p : ℝ) ≤ w) ∧ |v e| ≤ 1) ∧
      ∀ m : ℕ, 0 < m →
        |(if preSieved w m then (1 : ℝ) else 0) - (∑ e ∈ E, if e ∣ m then v e else 0)| ≤
          ∑ e ∈ E, if e ∣ m ∧ J ≤ e.primeFactors.card then (1 : ℝ) else 0 := by
  let P := Nat.primesLE ⌊w⌋₊
  let F := P.powerset.filter fun s => s.card ≤ J
  let d := fun s : Finset ℕ => ∏ p ∈ s, p
  let E := F.image d
  let a := fun j : ℕ => if j < J then (-1 : ℝ) ^ j else 0
  have hp (s : Finset ℕ) (hs : s ⊆ P) (p : ℕ) (h : p ∈ s) : p.Prime :=
    (Nat.mem_primesLE.mp (hs h)).2
  have he (s : Finset ℕ) (hs : s ⊆ P) : (d s).primeFactors = s := Nat.primeFactors_prod (hp s hs)
  have hl (p : ℕ) (h : p ∈ P) : (p : ℝ) ≤ w :=
    (Nat.le_floor_iff (zero_le_one.trans hw)).mp (Nat.mem_primesLE.mp h).1
  refine ⟨E,fun e => a e.primeFactors.card,?_,?_⟩
  · intro e h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨hs,hc⟩ := mem_filter.mp hs
    have hsub := mem_powerset.mp hs
    rw [he s hsub]
    refine ⟨?_,?_,fun p h => hl p (hsub h),?_⟩
    · apply squarefree_prod_of_pairwise_isCoprime
      · intro p h q k hne
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp s hsub p h)
          (hp s hsub q k)).mpr hne)
      exact fun p h => (hp s hsub p h).prime.squarefree
    · unfold d
      rw [Nat.cast_prod]
      have hprod : (∏ p ∈ s, (p : ℝ)) ≤ ∏ _p ∈ s, w :=
        prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) (fun p h => hl p (hsub h))
      rw [prod_const] at hprod
      exact hprod.trans (pow_le_pow_right₀ hw hc)
    · dsimp only [a]
      split <;> simp [abs_pow]
  intro m hm
  let D := P ∩ m.primeFactors
  have hD : preSieved w m ↔ D = ∅ := by
    constructor
    · intro h
      exact eq_empty_iff_forall_notMem.mpr fun p hmem =>
        (h p (mem_inter.mp hmem).2).not_ge (hl p (mem_inter.mp hmem).1)
    · intro h p hmem
      by_contra! hle
      have hi : p ∈ D := mem_inter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨Nat.le_floor hle,Nat.prime_of_mem_primeFactors hmem⟩,hmem⟩
      simp [h] at hi
  have hmap (f : ℕ → ℝ) :
      (∑ e ∈ E, if e ∣ m then f e.primeFactors.card else 0) =
      ∑ s ∈ D.powerset, if s.card ≤ J then f s.card else 0 := by
    rw [← sum_filter,← sum_filter]
    symm
    have sub (s : Finset ℕ) (h : s ∈ D.powerset.filter fun s => s.card ≤ J) : s ⊆ P :=
      (mem_powerset.mp (mem_filter.mp h).1).trans inter_subset_left
    refine sum_bij (fun s _ => d s) ?_ ?_ ?_ ?_
    · intro s h
      have hd := (mem_powerset.mp (mem_filter.mp h).1).trans (inter_subset_right (s₁ := P))
      exact mem_filter.mpr ⟨mem_image.mpr ⟨s,mem_filter.mpr
        ⟨mem_powerset.mpr (sub s h),(mem_filter.mp h).2⟩,rfl⟩,
        (prod_dvd_prod_of_subset _ _ (fun p => p) hd).trans (Nat.prod_primeFactors_dvd m)⟩
    · intro s hs t ht h
      rw [← he s (sub s hs),← he t (sub t ht),h]
    · intro e h
      obtain ⟨he',hd⟩ := mem_filter.mp h
      obtain ⟨s,hs,rfl⟩ := mem_image.mp he'
      have hp' := mem_powerset.mp (mem_filter.mp hs).1
      refine ⟨s,mem_filter.mpr ⟨mem_powerset.mpr ?_,(mem_filter.mp hs).2⟩,rfl⟩
      intro p h
      exact mem_inter.mpr ⟨hp' h,Nat.mem_primeFactors.mpr ⟨hp s hp' p h,
        (dvd_prod_of_mem (fun p : ℕ => p) h).trans hd,hm.ne'⟩⟩
    · intro s hs
      rw [he s (sub s hs)]
  simp_rw [ite_and]
  rw [if_congr hD rfl rfl,hmap a,hmap (fun j => if J ≤ j then 1 else 0)]
  have ha (s : Finset ℕ) : (if s.card ≤ J then a s.card else 0) =
      if s.card < J then (-1 : ℝ) ^ s.card else 0 := by
    unfold a
    split_ifs <;> first | rfl | omega
  have hb (s : Finset ℕ) : (if s.card ≤ J then (if J ≤ s.card then (1 : ℝ) else 0) else 0) =
      if s.card = J then (1 : ℝ) else 0 := by
    split_ifs <;> first | rfl | omega
  simp_rw [ha,hb]
  exact pre_sieve_alternating D hJ

private theorem pre_sieve_scales (A C : ℕ) :
    ∀ᶠ X : ℝ in atTop, 1 ≤ log X ^ C ∧ ∃ J : ℕ, 0 < J ∧
      log X ^ A ≤ (2 : ℝ) ^ J ∧ (log X ^ C) ^ J ≤ X ^ (0.00000025 : ℝ) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let a := (A : ℝ) / log 2
  have ha : 0 ≤ a := by unfold a; positivity
  have hsmall : Tendsto (fun X : ℝ => (a+2) * C * ((log (log X)) ^ 2 / log X))
      atTop (𝓝 0) := by
    have ht := (isLittleO_log_rpow_rpow_atTop (2 : ℕ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    simpa only [Function.comp_apply, rpow_natCast, rpow_one, mul_zero]
      using (ht.comp tendsto_log_atTop).const_mul ((a+2) * C)
  filter_upwards [eventually_gt_atTop 1, tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1,
    hsmall.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 0.00000025))]
    with X hX hl hll hs
  change 1 ≤ log (log X) at hll
  let J := ⌈a * log (log X)⌉₊ + 1
  have hl0 := log_pos hX
  have hll0 := zero_le_one.trans hll
  have hw := one_le_pow₀ hl (n := C)
  refine ⟨hw,J,Nat.succ_pos _,?_,?_⟩
  · apply (log_le_log_iff (pow_pos hl0 A) (by positivity : (0 : ℝ) < 2 ^ J)).mp
    rw [log_pow,log_pow]
    have hJ : a * log (log X) ≤ J :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hJ h2.le)
    unfold a
    field_simp
  · have hx := zero_lt_one.trans hX
    apply (log_le_log_iff (pow_pos (zero_lt_one.trans_le hw) J)
      (rpow_pos_of_pos hx (0.00000025 : ℝ))).mp
    rw [log_pow,log_pow,log_rpow hx]
    have hJ : (J : ℝ) ≤ (a + 2) * log (log X) := by
      unfold J
      rw [Nat.cast_add,Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (mul_nonneg ha hll0)]
    rw [← mul_div_assoc, div_le_iff₀ hl0] at hs
    refine (mul_le_mul_of_nonneg_right hJ (mul_nonneg (Nat.cast_nonneg C) hll0)).trans ?_
    linarith only [hs]

theorem pre_sieve_expansion (A C : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∃ (E : Finset ℕ) (v : ℕ → ℝ) (J : ℕ),
      log X ^ A ≤ (2 : ℝ) ^ J ∧
      (∀ e ∈ E, Squarefree e ∧ (e : ℝ) ≤ X ^ (0.00000025 : ℝ) ∧
        (∀ p : ℕ, p ∈ e.primeFactors → (p : ℝ) ≤ log X ^ C) ∧ |v e| ≤ 1) ∧
      ∀ m : ℕ, 0 < m →
        |(if preSieved (log X ^ C) m then (1 : ℝ) else 0) - (∑ e ∈ E, if e ∣ m then v e else 0)| ≤
          ∑ e ∈ E, if e ∣ m ∧ J ≤ e.primeFactors.card then (1 : ℝ) else 0 := by
  filter_upwards [pre_sieve_scales A C] with X hx
  obtain ⟨hw,J,hJ,hlog,hpow⟩ := hx
  obtain ⟨E,v,he,hm⟩ := pre_sieve_finite hw hJ
  refine ⟨E,v,J,hlog,?_,hm⟩
  intro e h
  obtain ⟨hs,hl,hp,hv⟩ := he e h
  exact ⟨hs,hl.trans hpow,hp,hv⟩

end PrimeGapChains
