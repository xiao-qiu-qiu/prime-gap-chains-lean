import SingularCRT
import ResidueCount
import Mathlib.Data.Finset.Max

/-! Transfer the complete CRT mean to a box of integer shifts, retaining repeated tuples. -/

open Finset
noncomputable section
namespace PrimeGapChains

variable {s q : ℕ}

/-- The original shifts are integers. CRT is used only to evaluate the local factors. -/
def shiftSingular (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (a : Fin s → ℕ) : ℝ :=
  truncatedSingular (tupleEquiv P hP s (fun i => (a i : ZMod (period P))))

theorem shiftSingular_eq (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (a : Fin s → ℕ) :
    shiftSingular P hP a = ∏ p ∈ P,
      (1 - ((univ.image (fun i => a i % p)).card : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ s := by
  rw [← prod_attach]
  apply prod_congr rfl
  intro p _
  let f := tupleEquiv P hP s (fun i => (a i : ZMod (period P))) p
  have he : (fun i => a i % p.val) = Fin.val ∘ f := by
    funext i
    exact (residueEquiv_natCast P hP (a i) p).symm
  have hc : (univ.image (fun i => a i % p.val)).card = (univ.image f).card := by
    rw [he, ← image_image, card_image_of_injective _ Fin.val_injective]
  rw [hc]
  rfl

theorem truncatedSingular_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (a : CRTTuples P s) : 0 ≤ truncatedSingular a := by
  apply prod_nonneg
  intro p _
  have hp : (1 : ℝ) < p.val := by exact_mod_cast (hP p.val p.property).one_lt
  have hcard : ((univ.image (a p)).card : ℝ) ≤ p.val := by
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin p.val)
  have hp0 := zero_lt_one.trans hp
  exact div_nonneg (sub_nonneg.mpr ((div_le_one hp0).mpr hcard))
    (pow_nonneg (sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)) _)

namespace ResidueCount

/-- The fiber of a residue vector is the product of its one-dimensional fibers. -/
theorem box_mean [NeZero q] (S : Fin s → Finset ℕ) (F : (Fin s → ZMod q) → ℝ) :
    (∑ a ∈ Fintype.piFinset S, F (fun i => (a i : ZMod q))) / (∏ i, ((S i).card : ℝ)) =
      ∑ r : Fin s → ZMod q, (∏ i, mass (S i) (r i)) * F r := by
  let reduce (a : Fin s → ℕ) (i : Fin s) := (a i : ZMod q)
  have fiber (r : Fin s → ZMod q) :
      ((Fintype.piFinset S).filter (fun a => reduce a = r)).card = ∏ i, count (S i) (r i) := by
    have he : (Fintype.piFinset S).filter (fun a => reduce a = r) =
        Fintype.piFinset (fun i => (S i).filter fun x : ℕ => (x : ZMod q) = r i) := by
      ext a
      simp only [mem_filter, Fintype.mem_piFinset, funext_iff, reduce, forall_and]
    rw [he, Fintype.card_piFinset]
    rfl
  rw [← sum_fiberwise _ reduce, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro r _
  have hsum : ∑ a ∈ (Fintype.piFinset S).filter (fun a => reduce a = r), F (reduce a) =
      (∏ i, (count (S i) (r i) : ℝ)) * F r := by
    rw [sum_congr rfl (g := fun _ => F r) (fun a ha => congrArg F (mem_filter.mp ha).2),
      sum_const, nsmul_eq_mul, fiber, Nat.cast_prod]
  change (∑ a ∈ (Fintype.piFinset S).filter (fun a => reduce a = r), F (reduce a)) * _ = _
  rw [hsum]
  simp only [mass, prod_div_distrib]
  rw [div_eq_mul_inv]
  ring

theorem mass_bounds [NeZero q] {S : Finset ℕ} {δ : ℝ} (hS : S.Nonempty) (r : ZMod q)
    (h : |(count S r : ℝ) - S.card / (q : ℝ)| ≤ δ * S.card / q) :
    max 0 (1 - δ) / q ≤ mass S r ∧ mass S r ≤ (1 + δ) / q := by
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  obtain ⟨hl, hu⟩ := abs_le.mp h
  unfold mass
  rw [le_div_iff₀ hcard, div_le_iff₀ hcard]
  constructor
  · rcases max_choice (0 : ℝ) (1 - δ) with e | e
    · rw [e, zero_div, zero_mul]; positivity
    · rw [e, div_mul_eq_mul_div, sub_mul, one_mul, sub_div]
      linarith
  · rw [div_mul_eq_mul_div, add_mul, one_mul, add_div]
    linarith

/-- Trim all other intervals at the right endpoint of a leftmost one. The resulting
union is disjoint from that interval and has a representation with one fewer piece. -/
theorem count_interval_union {ι : Type*} [NeZero q] (J : Finset ι) (a b : ι → ℕ) (r : ZMod q) :
    let S := J.biUnion fun j => Ico (a j) (b j)
    |(count S r : ℝ) - (S.card : ℝ) / q| ≤ J.card := by
  classical
  induction J using Finset.strongInductionOn generalizing a with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · simp [count]
    obtain ⟨i, hi, hlo⟩ := J.exists_min_image a hJ
    let A := Ico (a i) (b i)
    let B := (J.erase i).biUnion fun j => Ico (max (a j) (b i)) (b j)
    have he : (J.biUnion fun j => Ico (a j) (b j)) = A ∪ B := by
      ext x
      simp only [A, B, mem_union, mem_biUnion, mem_Ico, mem_erase, max_le_iff]
      constructor
      · rintro ⟨j, hj, haj, hbj⟩
        rcases lt_or_ge x (b i) with hx | hx
        · exact Or.inl ⟨(hlo j hj).trans haj, hx⟩
        · have hne : j ≠ i := by rintro rfl; omega
          exact Or.inr ⟨j, ⟨hne, hj⟩, ⟨haj, hx⟩, hbj⟩
      · rintro (hx | ⟨j, ⟨_, hj⟩, ⟨haj, _⟩, hbj⟩)
        · exact ⟨i, hi, hx⟩
        · exact ⟨j, hj, haj, hbj⟩
    have hd : Disjoint A B := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hy
      exact (mem_Ico.mp hx).2.not_ge ((le_max_right _ _).trans (mem_Ico.mp hj).1)
    have hc : count (A ∪ B) r = count A r + count B r := by
      unfold count
      rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
    have hB : |(count B r : ℝ) - (B.card : ℝ) / q| ≤ (J.erase i).card :=
      ih _ (erase_ssubset hi) (fun j => max (a j) (b i))
    have hA : |(count A r : ℝ) - (A.card : ℝ) / q| < 1 := count_Ico _ _ _
    dsimp only
    rw [he, hc, card_union_of_disjoint hd, Nat.cast_add, Nat.cast_add, add_div,
      add_sub_add_comm, ← card_erase_add_one hi, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ)]
    exact (abs_add_le _ _).trans (add_le_add hA.le hB)

end ResidueCount

open ResidueCount

/-- Any box with small pointwise discrepancy has a multiplicatively controlled mean. -/
theorem shift_mean_bounds (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (S : Fin s → Finset ℕ) (hS : ∀ i, (S i).Nonempty) {δ : ℝ}
    (h : ∀ i (r : ZMod (period P)), |(count (S i) r : ℝ) - (S i).card / (period P : ℝ)| ≤
      δ * (S i).card / period P) :
    let M := (∑ a ∈ Fintype.piFinset S, shiftSingular P hP a) / (∏ i, ((S i).card : ℝ))
    max 0 (1 - δ) ^ s ≤ M ∧ M ≤ (1 + δ) ^ s := by
  let _ : NeZero (period P) := ⟨period_ne P hP⟩
  let F (r : Fin s → ZMod (period P)) := truncatedSingular (tupleEquiv P hP s r)
  have hF (r) : 0 ≤ F r := truncatedSingular_nonneg hP _
  have uniform (b : ℝ) : ∑ r, (∏ _ : Fin s, b / (period P : ℝ)) * F r = b ^ s := by
    simp only [prod_const, card_univ, Fintype.card_fin, ← mul_sum, div_pow]
    rw [div_mul_eq_mul_div, mul_div_assoc, show (∑ r, F r) / (period P : ℝ)^s = 1 from
      singular_period_mean P hP s, mul_one]
  have hm (i) (r : Fin s → ZMod (period P)) := mass_bounds (hS i) (r i) (h i (r i))
  dsimp only
  rw [show (∑ a ∈ Fintype.piFinset S, shiftSingular P hP a) / (∏ i, ((S i).card : ℝ)) = _
    from box_mean S F]
  constructor
  · rw [← uniform (max 0 (1 - δ))]
    exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
      (prod_le_prod₀ (fun _ _ => div_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
        (fun i _ => (hm i r).1)) (hF r)
  · rw [← uniform (1 + δ)]
    exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
      (prod_le_prod₀ (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (fun i _ => (hm i r).2)) (hF r)

/-- Intervals may coincide or overlap within and across coordinates.
The loss is controlled by `δ ≥ Q * (# intervals) / (# shifts)`. -/
theorem interval_mean_bounds {ι : Type*} (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (S : Fin s → Finset ℕ) (hS : ∀ i, (S i).Nonempty) (J : Fin s → Finset ι)
    (a b : Fin s → ι → ℕ) (he : ∀ i, S i = (J i).biUnion fun j => Ico (a i j) (b i j))
    {δ : ℝ} (hδ : ∀ i, (period P : ℝ) * (J i).card ≤ δ * (S i).card) :
    let M := (∑ x ∈ Fintype.piFinset S, shiftSingular P hP x) / (∏ i, ((S i).card : ℝ))
    max 0 (1 - δ) ^ s ≤ M ∧ M ≤ (1 + δ) ^ s := by
  let _ : NeZero (period P) := ⟨period_ne P hP⟩
  apply shift_mean_bounds P hP S hS
  intro i r
  refine le_trans ?_ ((le_div_iff₀ (by exact_mod_cast NeZero.pos (period P) : (0 : ℝ) < period P)).mpr
    ((mul_comm _ _).le.trans (hδ i)))
  rw [he i]
  exact count_interval_union (J i) (a i) (b i) r

end PrimeGapChains

end
