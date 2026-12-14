import ShiftBVDefs
import MainTerm

open Finset Real AnalyticNumberTheory.PrimeDistribution
open scoped Classical
noncomputable section
namespace PrimeGapChains
namespace ShiftModel

variable {ι : Type*} [Fintype ι]

theorem extend_lcm (g : ι → ℕ) (d : ℕ) :
    univ.lcm (extendTuple g d) = d.lcm (univ.lcm g) := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    rintro (_|i) _
    · exact Nat.dvd_lcm_left _ _
    · exact (dvd_lcm (mem_univ i)).trans (Nat.dvd_lcm_right _ _)
  · refine Nat.lcm_dvd (dvd_lcm (mem_univ none)) (Finset.lcm_dvd fun i _ => ?_)
    exact dvd_lcm (mem_univ (some i))

theorem extend_system (g u : ι → ℕ) (d b n : ℕ) :
    DivisorSystem univ (extendTuple g d) (extendTuple u b) n ↔
      d ∣ n + b ∧ DivisorSystem univ g u n := by
  constructor
  · exact fun h => ⟨h none (mem_univ _), fun i _ => h (some i) (mem_univ _)⟩
  · rintro ⟨hd,hg⟩ (_|i) _
    · exact hd
    · exact hg i (mem_univ i)

theorem mark_extend_iff {g u : ι → ℕ} {a b d : ℕ}
    (hmark : ∀ p : ℕ, p.Prime → p ∣ d → ¬a ≡ b [MOD p])
    (hsep : ∀ p : ℕ, p.Prime → p ∣ d → ∀ i, p ∣ g i → ¬u i ≡ b [MOD p]) :
    MarkCompatible univ (extendTuple g d) (extendTuple u b) a ↔
      MarkCompatible univ g u a ∧ d.Coprime (univ.lcm g) := by
  constructor
  · rintro ⟨hc,hm⟩
    refine ⟨⟨fun p hp i _ hi j _ hj =>
      hc p hp (some i) (mem_univ _) hi (some j) (mem_univ _) hj,
      fun p hp i _ hi => hm p hp (some i) (mem_univ _) hi⟩,?_⟩
    by_contra h
    obtain ⟨p,hp,hpd,hpg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    obtain ⟨i,_,hi⟩ := (prime_dvd_tuple_lcm_iff hp).mp hpg
    exact hsep p hp hpd i hi (hc p hp (some i) (mem_univ _) hi none (mem_univ _) hpd)
  · rintro ⟨⟨hc,hm⟩,hcop⟩
    have hdisj (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) (i : ι) (hi : p ∣ g i) : False :=
      Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p,hp,hpd,hi.trans (dvd_lcm (mem_univ i))⟩ hcop
    constructor
    · rintro p hp (_|i) _ hi (_|j) _ hj
      · exact Nat.ModEq.rfl
      · exact (hdisj p hp hi j hj).elim
      · exact (hdisj p hp hj i hi).elim
      · exact hc p hp i (mem_univ _) hi j (mem_univ _) hj
    · rintro p hp (_|i) _ hi
      · exact hmark p hp hi
      · exact hm p hp i (mem_univ _) hi

theorem mark_extra {X w : ℝ} {g u : ι → ℕ} {a b d e : ℕ}
    (ha : (a : ℝ) ≤ w) (hb : (b : ℝ) ≤ w) (hab : a ≠ b)
    (hu : ∀ i, (u i : ℝ) ≤ w) (hub : ∀ i, u i ≠ b)
    (hd : Squarefree d) (he : Squarefree e)
    (hdp : ∀ p ∈ d.primeFactors, w < (p : ℝ))
    (hep : ∀ p ∈ e.primeFactors, (p : ℝ) ≤ w) :
    markedTupleMain X (extendTuple (extendTuple g e) d) (extendTuple (extendTuple u b) b) a =
      if d.Coprime (univ.lcm (extendTuple g e)) then
        markedTupleMain X (extendTuple g e) (extendTuple u b) a / d.totient else 0 := by
  have hlarge (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) :=
    hdp p (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne_zero⟩)
  have hs (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) :
      ∀ i, p ∣ extendTuple g e i → ¬extendTuple u b i ≡ b [MOD p] := by
    have hl := hlarge p hp hpd
    rintro (_|i) hi h
    · exact hl.not_ge (hep p (Nat.mem_primeFactors.mpr ⟨hp,hi,he.ne_zero⟩))
    · exact hub i (h.eq_of_lt_of_lt (Nat.cast_lt.mp ((hu i).trans_lt hl))
        (Nat.cast_lt.mp (hb.trans_lt hl)))
  have hm (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) : ¬a ≡ b [MOD p] :=
    fun h => hab (h.eq_of_lt_of_lt (Nat.cast_lt.mp (ha.trans_lt (hlarge p hp hpd)))
      (Nat.cast_lt.mp (hb.trans_lt (hlarge p hp hpd))))
  unfold markedTupleMain
  rw [mark_extend_iff hm hs]
  by_cases h : d.Coprime (univ.lcm (extendTuple g e))
  · rw [and_iff_left h,ite_eq_left h,extend_lcm (extendTuple g e) d,h.lcm_eq_mul,
      Nat.totient_mul h,Nat.cast_mul]
    split_ifs <;> ring
  · simp [h]

theorem main_nonneg_le {X : ℝ} (hx : 2 ≤ X) (hl : 1 ≤ log X) (g u : ι → ℕ) (a : ℕ) :
    0 ≤ markedTupleMain X g u a ∧
      markedTupleMain X g u a ≤ X / (univ.lcm g).totient := by
  have hx₀ : 0 < X := by linarith
  have hlog := log_pos (show 1 < 2 * X by linarith)
  have hl₀ := zero_lt_one.trans_le hl
  have he := mainTerm_bounds hx
  have hlo : 0 ≤ logIntegral (2*X) - logIntegral X :=
    nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ log X / log (2*X)).trans he.1)
      (by positivity)
  have hhi : logIntegral (2*X) - logIntegral X ≤ X := by
    have h := he.2
    rw [mainTerm, div_mul_eq_mul_div, div_le_one hx₀] at h
    exact (le_mul_of_one_le_left hlo hl).trans h
  unfold markedTupleMain
  split
  · exact ⟨div_nonneg hlo (Nat.cast_nonneg _),div_le_div_of_nonneg_right hhi (Nat.cast_nonneg _)⟩
  · exact ⟨le_rfl,by positivity⟩

end ShiftModel
end PrimeGapChains
