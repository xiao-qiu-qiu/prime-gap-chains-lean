import AnalyticNumberTheory.PrimeDistribution.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset Real
noncomputable section
namespace PrimeGapChains

def roughHarmonic (w R : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊R⌋₊ with (∀ p : ℕ, p ∈ n.primeFactors → w < (p : ℝ)), 1 / (n : ℝ)

theorem roughHarmonic_nonneg (w R : ℝ) : 0 ≤ roughHarmonic w R :=
  sum_nonneg fun n _ => div_nonneg zero_le_one (Nat.cast_nonneg n)

private def roughSet (P : Finset ℕ) (R : ℝ) : Finset ℕ :=
  (Icc 1 ⌊R⌋₊).filter (fun n => ∀ p ∈ P, ¬p ∣ n)

private def roughSum (P : Finset ℕ) (R : ℝ) : ℝ :=
  ∑ n ∈ roughSet P R, 1 / (n : ℝ)

private theorem rough_insert {P : Finset ℕ} {p : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hP : ∀ q ∈ P, q.Prime) (hp : p.Prime) (hn : p ∉ P) :
    roughSum (insert p P) R + (p : ℝ)⁻¹ * roughSum P (R / p) = roughSum P R := by
  have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have he : roughSet (insert p P) R = (roughSet P R).filter fun n => ¬p ∣ n := by
    ext n
    simp [roughSet,and_assoc,and_left_comm,and_comm]
  have hm : (p : ℝ)⁻¹ * roughSum P (R / p) =
      ∑ n ∈ roughSet P R with p ∣ n, 1 / (n : ℝ) := by
    unfold roughSum
    rw [mul_sum]
    refine sum_bij (fun m _ => p*m) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmem,hcop⟩ := mem_filter.mp hm
      obtain ⟨hl,hu⟩ := mem_Icc.mp hmem
      have hu' := (le_div_iff₀ hpos).mp ((Nat.le_floor_iff (div_nonneg hR hpos.le)).mp hu)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.mul_pos hp.pos hl,Nat.le_floor (by rw [Nat.cast_mul,mul_comm]; exact hu')⟩,?_⟩,
        dvd_mul_right _ _⟩
      intro q hq hd
      rcases (hP q hq).dvd_mul.mp hd with h | h
      · exact hn ((Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp h ▸ hq)
      · exact hcop q hq h
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
    · intro n hn
      obtain ⟨hn,hd⟩ := mem_filter.mp hn
      obtain ⟨m,rfl⟩ := hd
      obtain ⟨hm,hcop⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hm
      have hml : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at hl
      have hu' := (Nat.le_floor_iff hR).mp hu
      rw [Nat.cast_mul,mul_comm] at hu'
      exact ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨hml,Nat.le_floor ((le_div_iff₀ hpos).mpr hu')⟩,
        fun q hq h => hcop q hq (dvd_mul_of_dvd_right h p)⟩,rfl⟩
    · intro m _
      simp [Nat.cast_mul,one_div,mul_comm]
  rw [hm,roughSum,he,add_comm]
  exact sum_filter_add_sum_filter_not _ _ _

private theorem harmonic_real_bounds {R : ℝ} (hR : 1 ≤ R) :
    log R ≤ (∑ n ∈ Icc 1 ⌊R⌋₊, 1 / (n : ℝ)) ∧
    (∑ n ∈ Icc 1 ⌊R⌋₊, 1 / (n : ℝ)) ≤ 1 + log R := by
  have hp : (0 : ℝ) < ⌊R⌋₊ := by exact_mod_cast Nat.le_floor hR
  have hl' := log_add_one_le_harmonic ⌊R⌋₊
  rw [Nat.cast_add, Nat.cast_one] at hl'
  have hl := (log_le_log (zero_lt_one.trans_le hR) (Nat.lt_floor_add_one R).le).trans hl'
  have hu := (harmonic_le_one_add_log ⌊R⌋₊).trans
    (add_le_add_right (log_le_log hp (Nat.floor_le (zero_le_one.trans hR))) _)
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    using And.intro hl hu

private theorem rough_tail (P : Finset ℕ) {R U : ℝ} (hU : 1 ≤ U) (hUR : U ≤ R) :
    roughSum P R - roughSum P U ≤ 1 + log R - log U := by
  have hsub : Icc 1 ⌊U⌋₊ ⊆ Icc 1 ⌊R⌋₊ := Icc_subset_Icc le_rfl (Nat.floor_mono hUR)
  have hsub' : roughSet P U ⊆ roughSet P R := filter_subset_filter _ hsub
  have hs : roughSet P R \ roughSet P U ⊆ Icc 1 ⌊R⌋₊ \ Icc 1 ⌊U⌋₊ := by
    intro n hn
    obtain ⟨hr,hu⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hmem,hcop⟩ := mem_filter.mp hr
    exact Finset.mem_sdiff.mpr ⟨hmem,fun h => hu (mem_filter.mpr ⟨h,hcop⟩)⟩
  have hm := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (n : ℝ)) hs
    (fun _ _ _ => by positivity)
  unfold roughSum
  linarith only [hm,sum_sdiff (f := fun n : ℕ => 1 / (n : ℝ)) hsub,
    sum_sdiff (f := fun n : ℕ => 1 / (n : ℝ)) hsub',
    (harmonic_real_bounds hU).1,(harmonic_real_bounds (hU.trans hUR)).2]

private theorem rough_sum_le {w R : ℝ} (hw : 2 ≤ w) (hR : w ≤ R) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ w) :
    roughSum P R ≤ (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) * (1 + log R) + (1 + log w) := by
  have hw' : 1 ≤ w := by linarith
  induction P using Finset.induction_on with
  | empty =>
    simpa [roughSum,roughSet] using (harmonic_real_bounds (hw'.trans hR)).2.trans
      (le_add_of_nonneg_right (add_nonneg zero_le_one (log_nonneg hw')))
  | @insert p P hn ih =>
    obtain ⟨hp,hpw⟩ := hP p (mem_insert_self _ _)
    have hP' := fun q hq => hP q (mem_insert_of_mem hq)
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hp0 := zero_lt_one.trans hp'
    have hr := zero_lt_one.trans_le (hw'.trans hR)
    have h1 := rough_insert hr.le (fun q hq => (hP' q hq).1) hp hn
    have h2 := rough_tail P ((one_le_div hp0).mpr (hpw.trans hR))
      (div_le_self hr.le hp'.le)
    rw [log_div hr.ne' hp0.ne'] at h2
    have h3 : roughSum P R - roughSum P (R / p) ≤ 1 + log w := by
      linarith only [h2, log_le_log hp0 hpw]
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hp0.le)
    have h5 := mul_le_mul_of_nonneg_left (ih hP')
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp'.le))
    rw [prod_insert hn]
    linarith only [h1,h4,h5]

theorem roughHarmonic_le {w R : ℝ} (hw : 2 ≤ w) (hR : w ≤ R) :
    roughHarmonic w R ≤ (∏ p ∈ Nat.primesLE ⌊w⌋₊, (1 - (p : ℝ)⁻¹)) *
      (1 + log R) + (1 + log w) := by
  have hw' : 0 ≤ w := by linarith
  have hP (p : ℕ) (hp : p ∈ Nat.primesLE ⌊w⌋₊) : p.Prime ∧ (p : ℝ) ≤ w := by
    rw [Nat.mem_primesLE] at hp
    exact ⟨hp.2,(Nat.le_floor_iff hw').mp hp.1⟩
  refine le_trans ?_ (rough_sum_le hw hR _ hP)
  unfold roughHarmonic roughSum
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro n hn
  obtain ⟨hm,hf⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hm,fun p hp hd => ?_⟩
  have hn : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hm).1
  exact (hf p (Nat.mem_primeFactors.mpr ⟨(hP p hp).1,hd,hn⟩)).not_ge (hP p hp).2

end PrimeGapChains
