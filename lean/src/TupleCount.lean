import Congruences
import Shift
import WeightedBV
import ResidueCount

/-! Counting a single tuple of squarefree divisors on a real dyadic interval. -/

open Finset AnalyticNumberTheory.PrimeDistribution
open scoped Classical

namespace PrimeGapChains

variable {ι : Type*} [Fintype ι] {X : ℝ} {d : ι → ℕ}

noncomputable def tupleCount (X : ℝ) (d b : ι → ℕ) : ℝ :=
  #{m ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊ | DivisorSystem univ d b m}

noncomputable def tupleMain (X : ℝ) (d b : ι → ℕ) : ℝ :=
  if ShiftCompatible univ d b then X / univ.lcm d else 0

noncomputable def markedTupleCount (X : ℝ) (d b : ι → ℕ) (a : ℕ) : ℝ :=
  #{m ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊ | DivisorSystem univ d b m ∧ (m + a).Prime}

noncomputable def markedTupleMain (X : ℝ) (d b : ι → ℕ) (a : ℕ) : ℝ :=
  if MarkCompatible univ d b a then
    (logIntegral (2 * X) - logIntegral X) / (univ.lcm d).totient else 0

theorem tupleCount_error (b : ι → ℕ) (hX : 2 ≤ X) (hd : ∀ i, Squarefree (d i)) :
    |tupleCount X d b - tupleMain X d b| ≤ 2 := by
  have hd' : ∀ i ∈ univ, Squarefree (d i) := fun i _ => hd i
  unfold tupleCount tupleMain
  by_cases hc : ShiftCompatible univ d b
  · obtain ⟨r, ⟨_, hr⟩, _⟩ := (compatible_iff_unique_class hd').mp hc
    simp only [hc, ite_true, hr]
    have hx : 0 ≤ X := by linarith
    have hq := Nat.pos_of_ne_zero (tuple_lcm_squarefree hd').ne_zero
    have hq' : (1 : ℝ) ≤ univ.lcm d := by exact_mod_cast hq
    have hqabs : |(↑(univ.lcm d) : ℝ)| = ↑(univ.lcm d) := abs_of_nonneg (Nat.cast_nonneg _)
    have hf : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
    have hlen : |((⌊2 * X⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) / univ.lcm d - X / univ.lcm d| ≤ 1 := by
      rw [← sub_div, abs_div, Nat.cast_sub hf, hqabs,
        div_le_iff₀ (by positivity), one_mul]
      apply le_trans _ hq'
      apply abs_le.mpr
      constructor <;> linarith [Nat.floor_le hx, Nat.floor_le (by positivity : 0 ≤ 2 * X),
        Nat.lt_floor_add_one X, Nat.lt_floor_add_one (2 * X)]
    exact (abs_sub_le _ _ _).trans ((add_le_add
      (ResidueCount.Ioc_modEq hq ⌊X⌋₊ ⌊2 * X⌋₊ r).le hlen).trans (by norm_num))
  · have he : ∀ m, ¬DivisorSystem univ d b m := fun _ hm => hc hm.compatible
    simp [he, hc]

private theorem piAP_sub_eq_card {x y : ℝ} (hxy : x ≤ y) (q r : ℕ) :
    piAP y q r - piAP x q r =
      (#{p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊ | p.Prime ∧ p ≡ r [MOD q]} : ℝ) := by
  let P := fun z : ℝ => (Ioc 0 ⌊z⌋₊).filter (fun p => p.Prime ∧ p ≡ r [MOD q])
  have hs : P x ⊆ P y := filter_subset_filter _ (Ioc_subset_Ioc le_rfl (Nat.floor_mono hxy))
  have he : P y \ P x = (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun p => p.Prime ∧ p ≡ r [MOD q]) := by
    ext p
    simp only [P, mem_sdiff, mem_filter, mem_Ioc]
    aesop (add safe (by omega))
  rw [piAP, piAP, primeCountingAP_eq_card_Ioc, primeCountingAP_eq_card_Ioc, ← he,
    card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]

private theorem markedTupleCount_eq (b : ι → ℕ) (a r : ℕ) (hX : 0 ≤ X)
    (hr : ∀ m, DivisorSystem univ d b m ↔ m + a ≡ r [MOD univ.lcm d]) :
    markedTupleCount X d b a =
      piAP (2 * X + a) (univ.lcm d) r - piAP (X + a) (univ.lcm d) r := by
  rw [piAP_sub_eq_card (by linarith), Nat.floor_add_natCast hX,
    Nat.floor_add_natCast (by positivity : 0 ≤ 2 * X)]
  unfold markedTupleCount
  apply congrArg Nat.cast
  apply card_bij (fun m _ => m + a)
  · intro m hm
    obtain ⟨hm, hd, hp⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.add_lt_add_right (mem_Ioc.mp hm).1 a,
      Nat.add_le_add_right (mem_Ioc.mp hm).2 a⟩, hp, (hr m).mp hd⟩
  · intro m _ n _ h
    exact Nat.add_right_cancel h
  · intro p hp
    obtain ⟨hp, hprime, he⟩ := mem_filter.mp hp
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hp
    have hpa : p - a + a = p := by omega
    refine ⟨p - a, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩, hpa⟩
    rw [hr, hpa]
    exact ⟨he, hprime⟩

theorem markedTupleCount_error (b : ι → ℕ) (a : ℕ) (hX : 2 ≤ X)
    (hd : ∀ i, Squarefree (d i)) (hq : (↑(univ.lcm d) : ℝ) ≤ X) :
    ∃ r : ℕ, r.Coprime (univ.lcm d) ∧
      |markedTupleCount X d b a - markedTupleMain X d b a| ≤ apError X (univ.lcm d) r + a := by
  have hd' : ∀ i ∈ univ, Squarefree (d i) := fun i _ => hd i
  have hx : 0 ≤ X := by linarith
  by_cases hc : MarkCompatible univ d b a
  · obtain ⟨r, _, hcop, hr⟩ := (marked_iff_reduced_class hd').mp hc
    refine ⟨r, hcop, ?_⟩
    rw [markedTupleCount_eq b a r hx hr]
    simp only [markedTupleMain, hc, ite_true]
    refine (abs_sub_le _ (piAP (2 * X) (univ.lcm d) r - piAP X (univ.lcm d) r) _).trans ?_
    rw [add_comm (apError X (univ.lcm d) r) (a : ℝ)]
    exact add_le_add (interval_shift hx (by positivity : 0 ≤ 2 * X) a (univ.lcm d) r) le_rfl
  · refine ⟨1, Nat.coprime_one_left _, ?_⟩
    have he : markedTupleCount X d b a = 0 := by
      unfold markedTupleCount
      rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      intro m hm h
      have hm' : X < (m : ℝ) := (Nat.floor_lt hx).mp (mem_Ioc.mp hm).1
      have hlt : univ.lcm d < m + a :=
        lt_of_lt_of_le (Nat.cast_lt.mp (hq.trans_lt hm')) (Nat.le_add_right m a)
      exact no_prime_of_incompatible hc (tuple_lcm_squarefree hd').ne_zero hlt h.1 h.2
    simp only [he, markedTupleMain, hc, ite_false, sub_zero, abs_zero]
    exact add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

end PrimeGapChains
