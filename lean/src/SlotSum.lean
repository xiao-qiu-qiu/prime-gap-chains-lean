import SlotMatching
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-! Normalized sums over injective assignments of values to colored slots. -/

open Finset Function
open scoped Classical
noncomputable section
namespace PrimeGapChains

variable {J κ : Type*} [Fintype J] [DecidableEq J]

def slotSum (color : J → κ) (B : κ → Finset ℕ) (v : J → ℕ → ℝ) (n : J → ℕ) : ℝ :=
  (∑ a ∈ Fintype.piFinset (fun i : Slot n => B (color i.1)) with Injective a,
    ∏ i, v i.1 (a i)) / ∏ j, ((n j).factorial : ℝ)

variable {n : J → ℕ} {color : J → κ} {B : κ → Finset ℕ} {v : J → ℕ → ℝ}

theorem slotSum_zero (color : J → κ) (B : κ → Finset ℕ) (v : J → ℕ → ℝ) :
    slotSum color B v 0 = 1 := by
  let : IsEmpty (Slot (0 : J → ℕ)) := ⟨fun i => Fin.elim0 i.2⟩
  have hinj (a : Slot (0 : J → ℕ) → ℕ) : Injective a := fun {i} => isEmptyElim i
  simp [slotSum, hinj]

omit [Fintype J] in
private theorem delete_slot_equiv (i : Slot n) :
    ∃ e : Option (Slot (n - Pi.single i.1 1)) ≃ Slot n,
      e none = i ∧ ∀ j, (e (some j)).1 = j.1 := by
  let D (j : J) := {k : Fin (n j) // (⟨j,k⟩ : Slot n) ≠ i}
  have hc (j : J) : Fintype.card (Fin ((n - Pi.single i.1 1 : J → ℕ) j)) =
      Fintype.card (D j) := by
    obtain ⟨r, x⟩ := i
    dsimp [D]
    rw [Fintype.card_fin, Fintype.card_subtype_compl]
    by_cases hj : j = r
    · subst j
      simp
    · simp [hj, Pi.single_eq_of_ne]
  let a : Slot (n - Pi.single i.1 1) ≃ Sigma D :=
    Equiv.sigmaCongrRight fun j => Fintype.equivOfCardEq (hc j)
  let b : Sigma D ≃ {j : Slot n // j ≠ i} :=
    { toFun := fun j => ⟨⟨j.1,j.2.val⟩, j.2.property⟩
      invFun := fun j => ⟨j.val.1, ⟨j.val.2, j.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨(a.trans b).optionCongr.trans (Equiv.optionSubtypeNe i), rfl, fun _ => rfl⟩

private def assignments (color : J → κ) (B : κ → Finset ℕ) (n : J → ℕ) :
    Finset (Slot n → ℕ) :=
  (Fintype.piFinset (fun i : Slot n => B (color i.1))).filter Injective

private def numerator (color : J → κ) (B : κ → Finset ℕ) (v : J → ℕ → ℝ) (n : J → ℕ) :=
  ∑ a ∈ assignments color B n, ∏ i, v i.1 (a i)

private theorem mem_assignments {a : Slot n → ℕ} :
    a ∈ assignments color B n ↔ (∀ i, a i ∈ B (color i.1)) ∧ Injective a := by
  rw [assignments, mem_filter, Fintype.mem_piFinset]

private theorem fixed_slot (i : Slot n) {x : ℕ} (hx : x ∈ B (color i.1)) (hv : ∀ j, v j x = 1) :
    (∑ a ∈ assignments color B n with a i = x, ∏ u, v u.1 (a u)) =
      numerator color (fun c => (B c).erase x) v (n - Pi.single i.1 1) := by
  obtain ⟨e, he, hcol⟩ := delete_slot_equiv i
  let K := Slot (n - Pi.single i.1 1)
  let extend := fun (a : K → ℕ) (j : Slot n) => (e.symm j).elim x a
  have hn (a : K → ℕ) : extend a i = x := by
    have hh : e.symm i = none := e.symm_apply_eq.mpr he.symm
    simp [extend, hh]
  have hs (a : K → ℕ) (j : K) : extend a (e (some j)) = a j := by simp [extend]
  unfold numerator
  refine sum_bij' (fun a _ j => a (e (some j))) (fun a _ => extend a) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha, hi⟩ := mem_filter.mp ha
    obtain ⟨hm, hinj⟩ := mem_assignments.mp ha
    refine mem_assignments.mpr ⟨fun j => mem_erase.mpr ⟨?_, ?_⟩,
      fun j k h => Option.some.inj (e.injective (hinj h))⟩
    · intro h
      have h' : e (some j) = e none := (hinj (h.trans hi.symm)).trans he.symm
      cases e.injective h'
    · simpa only [hcol] using hm (e (some j))
  · intro a ha
    obtain ⟨hm, hinj⟩ := mem_assignments.mp ha
    have hne (j : K) := (mem_erase.mp (hm j)).1
    refine mem_filter.mpr ⟨mem_assignments.mpr ⟨?_, ?_⟩, hn a⟩
    · intro j
      obtain ⟨_ | k, rfl⟩ := e.surjective j
      · rw [he, hn]
        exact hx
      · rw [hs, hcol]
        exact (mem_erase.mp (hm k)).2
    · intro j k hjk
      obtain ⟨_ | j, rfl⟩ := e.surjective j
      · obtain ⟨_ | k, rfl⟩ := e.surjective k
        · rfl
        · rw [he, hn, hs] at hjk
          exact (hne k hjk.symm).elim
      · obtain ⟨_ | k, rfl⟩ := e.surjective k
        · rw [he, hn, hs] at hjk
          exact (hne j hjk).elim
        · rw [hs, hs] at hjk
          rw [hinj hjk]
  · intro a ha
    funext j
    obtain ⟨_ | k, rfl⟩ := e.surjective j
    · rw [he, hn, (mem_filter.mp ha).2]
    · exact hs _ _
  · exact fun a _ => funext (hs a)
  · intro a ha
    rw [← e.prod_comp (fun j => v j.1 (a j)), Fintype.prod_option, he,
      (mem_filter.mp ha).2, hv, one_mul]
    simp only [hcol]

private theorem split_assignments (color : J → κ) (B : κ → Finset ℕ) (v : J → ℕ → ℝ)
    (n : J → ℕ) (x : ℕ) :
    numerator color B v n = numerator color (fun c => (B c).erase x) v n +
      ∑ i : Slot n, ∑ a ∈ assignments color B n with a i = x, ∏ u, v u.1 (a u) := by
  let A := assignments color B n
  have he : assignments color (fun c => (B c).erase x) n =
      A.filter (fun a => ∀ i, a i ≠ x) := by
    ext a
    simp only [A, mem_filter, mem_assignments, mem_erase, forall_and]
    tauto
  unfold numerator
  rw [he]
  simp_rw [sum_filter]
  rw [sum_comm (s := univ) (t := assignments color B n), ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  by_cases hn : ∀ i, a i ≠ x
  · simp [hn]
  · rw [ite_eq_right hn, zero_add]
    obtain ⟨i, hi⟩ := not_forall.mp hn
    have hix : a i = x := not_not.mp hi
    rw [sum_eq_single_of_mem i (mem_univ i), ite_eq_left hix]
    intro j _ hji
    exact ite_eq_right (fun hj => hji ((mem_assignments.mp ha).2 (hj.trans hix.symm)))

private theorem numerator_erase [DecidableEq κ] (color : J → κ) (n : J → ℕ)
    (hB : Pairwise (fun c d => Disjoint (B c) (B d))) {c : κ} {x : ℕ}
    (hx : x ∈ B c) (hv : ∀ j, v j x = 1) :
    numerator color B v n = numerator color (fun d => (B d).erase x) v n +
      ∑ j ∈ univ.filter (fun j => color j = c ∧ 0 < n j),
        (n j : ℝ) * numerator color (fun d => (B d).erase x) v (n - Pi.single j 1) := by
  rw [split_assignments color B v n x, Fintype.sum_sigma, sum_filter]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases hj : color j = c
  · by_cases hn : 0 < n j
    · rw [ite_eq_left ⟨hj, hn⟩]
      have hf (i : Fin (n j)) := fixed_slot (color := color) (B := B) (n := n)
        ⟨j, i⟩ (by simpa only [hj] using hx) hv
      exact (sum_congr rfl (fun i _ => hf i)).trans (by
        dsimp only
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
    · have hz : n j = 0 := Nat.eq_zero_of_not_pos hn
      let : IsEmpty (Fin (n j)) := ⟨fun t => by have := t.isLt; omega⟩
      simp [hn]
  · rw [ite_eq_right (fun h => hj h.1)]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro a ha
    obtain ⟨ha, he⟩ := mem_filter.mp ha
    have hmem := (mem_assignments.mp ha).1 ⟨j, i⟩
    rw [he] at hmem
    exact (disjoint_left.mp (hB hj) hmem hx).elim

private theorem slot_factorial (j : J) (hn : 0 < n j) :
    (∏ i, ((n i).factorial : ℝ)) =
    (n j : ℝ) * ∏ i, (((n - Pi.single j 1 : J → ℕ) i).factorial : ℝ) := by
  conv_rhs =>
    rhs
    rw [← mul_prod_erase _ _ (mem_univ j)]
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_assoc]
  congr 1
  · simp only [Pi.sub_apply, Pi.single_eq_same]
    exact_mod_cast (show (n j).factorial = n j * (n j - 1).factorial by
      simpa only [Nat.sub_add_cancel hn] using Nat.factorial_succ (n j - 1))
  · apply prod_congr rfl
    intro i hi
    simp [(mem_erase.mp hi).1]

/-- Removing a value of weight one either leaves the assignment unchanged or
uses exactly one slot. Its multiplicity cancels one factor of the factorial. -/
theorem slotSum_erase [DecidableEq κ] (color : J → κ) (n : J → ℕ)
    (hB : Pairwise (fun c d => Disjoint (B c) (B d))) {c : κ} {x : ℕ}
    (hx : x ∈ B c) (hv : ∀ j, v j x = 1) :
    slotSum color B v n = slotSum color (fun d => (B d).erase x) v n +
      ∑ j ∈ univ.filter (fun j => color j = c ∧ 0 < n j),
        slotSum color (fun d => (B d).erase x) v (n - Pi.single j 1) := by
  change numerator color B v n / _ = _
  rw [numerator_erase color n hB hx hv, add_div, sum_div]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hn := (mem_filter.mp hj).2.2
  rw [slot_factorial j hn, mul_div_mul_left _ _ (by positivity : (n j : ℝ) ≠ 0)]
  rfl

end PrimeGapChains
