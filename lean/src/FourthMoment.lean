import SlotWeight
import TensorMoment

/-! The fourth moment is a finite sum of unmarked tensor moments. -/

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGapChains

variable {J κ : Type*} [Fintype J] [DecidableEq J] [Fintype κ]
  {B : ℝ → κ → Finset ℕ} {ξ : κ → ℝ} {G : J → ℝ → ℝ} {b : J → ℝ}

namespace FourthMoment

abbrev Copies (r : Fin 4 → J → ℕ) := Σ t, Slot (r t)

def Separate (r : Fin 4 → J → ℕ) (p : Setoid (Copies r)) : Prop :=
  ∀ t (i j : Slot (r t)), p.r ⟨t, i⟩ ⟨t, j⟩ → i = j

def coeff (c : (J → ℕ) → ℝ) (r : Fin 4 → J → ℕ) : ℝ :=
  ∏ t, (c (r t) / ∏ j, (((r t) j).factorial : ℝ))

omit [Fintype κ] in
private theorem joint_sum (color : J → κ) (U : κ → Finset ℕ) (v : J → ℕ → ℝ)
    (c : (J → ℕ) → ℝ) (r : Fin 4 → J → ℕ) :
    (∏ t, c (r t) * slotSum color U v (r t)) =
      coeff c r * ∑ a ∈ Fintype.piFinset (U ∘ (fun i : Copies r => color i.2.1))
          with Separate r (Setoid.ker a), ∏ i, v i.2.1 (a i) := by
  let A (t : Fin 4) :=
    (Fintype.piFinset (fun i : Slot (r t) => U (color i.1))).filter Function.Injective
  have he (t : Fin 4) :
      c (r t) * slotSum color U v (r t) =
        c (r t) / (∏ j, (((r t) j).factorial : ℝ)) *
          ∑ a ∈ A t, ∏ i, v i.1 (a i) := by
    unfold slotSum A
    ring
  simp_rw [he]
  rw [prod_mul_distrib, prod_univ_sum]
  unfold coeff
  congr 1
  refine sum_bij' (fun a _ i => a i.1 i.2) (fun a _ t i => a ⟨t, i⟩) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have h := Fintype.mem_piFinset.mp ha
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Fintype.mem_piFinset.mp (mem_filter.mp (h i.1)).1 i.2,
      fun t _ _ he => (mem_filter.mp (h t)).2 he⟩
  · intro a ha
    obtain ⟨ha, hs⟩ := mem_filter.mp ha
    exact Fintype.mem_piFinset.mpr fun t => mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp ha ⟨t, i⟩),
        fun {i j} he => hs t i j he⟩
  · intros
    rfl
  · intros
    rfl
  · intro a _
    rw [Fintype.prod_sigma]

omit [Fintype κ] in
private theorem joint_mean (color : J → κ) (U : κ → Finset ℕ) (G : J → ℝ → ℝ) (X : ℝ)
    (c : (J → ℕ) → ℝ) (r : Fin 4 → J → ℕ) :
    (1 / X) * (∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, ∏ t, c (r t) *
      slotSum color U (fun j a => channelSum X (G j) n a) (r t)) =
      coeff c r * ∑ a ∈ Fintype.piFinset (U ∘ (fun i : Copies r => color i.2.1))
        with Separate r (Setoid.ker a),
          tensorAverage X (fun i : Copies r => G i.2.1) (a ∘ id) (none.map a) := by
  simp_rw [joint_sum color U _ c r]
  simp only [tensorAverage, Option.map_none, primeMark, one_mul, Function.comp_id]
  rw [← mul_sum, sum_comm, ← mul_sum]
  ring

private theorem joint_budget (hb : ∀ i, 0 < b i) {d : J → ℕ}
    (hd : 4 * (∑ i, (d i : ℝ) * b i) < 1) {r : Fin 4 → J → ℕ}
    (hr : ∀ t, r t ∈ degreeBox d) :
    ∑ i : Copies r, b i.2.1 < 1 := by
  rw [Fintype.sum_sigma]
  refine lt_of_le_of_lt ?_ hd
  have h (t : Fin 4) : (∑ i : Slot (r t), b i.1) ≤ ∑ j, (d j : ℝ) * b j := by
    rw [Fintype.sum_sigma]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_degreeBox.mp (hr t) i)) (hb i).le
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using
    sum_le_sum (s := univ) fun t _ => h t

omit [Fintype J] [DecidableEq J] in
private theorem unmarked_limit {I : Type*} [Fintype I] [inst : DecidableEq I]
    {g : I → ℝ → ℝ} {ρ : I → ℝ} (color : I → κ) (hB : Regions B ξ)
    (hdata : TensorData g ρ) (hs : ∑ i, ρ i < 1) (P : Setoid I → Prop) :
    ∃ A : ℝ, Tendsto (fun X => ∑ a ∈ Fintype.piFinset (B X ∘ color) with P (Setoid.ker a),
        tensorAverage X g (a ∘ id) (none.map a)) atTop (𝓝 A) := by
  have he : (fun a b : I => Classical.propDecidable (a = b)) = inst := Subsingleton.elim _ _
  subst inst
  obtain ⟨_, _, ht⟩ := tendsto_tensor_patterns hB color id none
    (fun i => .inl ⟨i, rfl⟩) hdata hs (by simp) P (by simp)
  exact ⟨_, ht⟩

private theorem joint_limit (color : J → κ) (hB : Regions B ξ)
    (hG : TensorData G b) (hb : ∀ i, 0 < b i) {d : J → ℕ}
    (hd : 4 * (∑ i, (d i : ℝ) * b i) < 1) (c : (J → ℕ) → ℝ)
    (r : Fin 4 → J → ℕ) (hr : ∀ t, r t ∈ degreeBox d) :
    ∃ A : ℝ, Tendsto (fun X : ℝ => (1 / X) * ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
      ∏ t, c (r t) * slotSum color (B X) (fun j a => channelSum X (G j) n a) (r t))
      atTop (𝓝 A) := by
  have hdata : TensorData (fun i : Copies r => G i.2.1) (fun i => b i.2.1) :=
    ⟨fun i => hG.smooth i.2.1, fun i => hG.compact i.2.1,
      fun i => hG.vanish i.2.1, fun i => hG.flat i.2.1⟩
  obtain ⟨A, ht⟩ := unmarked_limit (fun i : Copies r => color i.2.1) hB hdata
    (joint_budget hb hd hr) (Separate r)
  refine ⟨coeff c r * A, (ht.const_mul (coeff c r)).congr' ?_⟩
  exact Eventually.of_forall fun X => (joint_mean color (B X) G X c r).symm

end FourthMoment

theorem slotWeight_fourth_limit (color : J → κ) (hB : Regions B ξ)
    (hG : TensorData G b) (hb : ∀ i, 0 < b i) {d : J → ℕ}
    (hd : 4 * (∑ i, (d i : ℝ) * b i) < 1) (c : (J → ℕ) → ℝ) :
    ∃ A : ℝ, Tendsto (fun X : ℝ => (1 / X) * ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
      (slotWeight color (B X) G d c X n) ^ 4) atTop (𝓝 A) := by
  choose A hA using fun r : Fin 4 → ↥(degreeBox d) =>
    FourthMoment.joint_limit color hB hG hb hd c (fun t => (r t).val) (fun t => (r t).property)
  refine ⟨∑ r, A r, (tendsto_finsetSum univ (fun r _ => hA r)).congr' ?_⟩
  filter_upwards with X
  rw [← mul_sum, sum_comm]
  apply congrArg (fun y => (1 / X) * y)
  refine sum_congr rfl fun n _ => ?_
  unfold slotWeight
  conv_rhs => rw [← sum_attach]
  exact (Fintype.sum_pow (fun r : ↥(degreeBox d) => c r.val *
    slotSum color (B X) (fun j a => channelSum X (G j) n a) r.val) 4).symm

theorem slotWeight_fourth_bound (color : J → κ) (hB : Regions B ξ)
    (hG : TensorData G b) (hb : ∀ i, 0 < b i) {d : J → ℕ}
    (hd : 4 * (∑ i, (d i : ℝ) * b i) < 1) (c : (J → ℕ) → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      (1 / X) * ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, (slotWeight color (B X) G d c X n) ^ 4 ≤ C := by
  obtain ⟨A, hA⟩ := slotWeight_fourth_limit color hB hG hb hd c
  refine ⟨|A| + 1, by positivity, ?_⟩
  exact hA.eventually (ge_mem_nhds (by linarith [le_abs_self A]))

end PrimeGapChains
