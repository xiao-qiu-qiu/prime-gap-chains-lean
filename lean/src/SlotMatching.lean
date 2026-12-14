import PatternSplit
import Mathlib.Data.Fintype.Perm

/-! Counting equality patterns that match two copies of each color exactly. -/

open Finset
open scoped Classical
noncomputable section
namespace PrimeGapChains

abbrev Slot {J : Type*} (n : J → ℕ) := Σ j, Fin (n j)

variable {J : Type*} {n k : J → ℕ}

structure SlotMatching (p : Setoid (Slot n ⊕ Slot k)) : Prop where
  left : ∀ i j, p.r (.inl i) (.inl j) → i = j
  right : ∀ i j, p.r (.inr i) (.inr j) → i = j
  toRight : ∀ i, ∃ j, p.r (.inl i) (.inr j)
  toLeft : ∀ j, ∃ i, p.r (.inl i) (.inr j)
  color : ∀ i j, p.r (.inl i) (.inr j) → i.1 = j.1

namespace SlotMatching

variable {p : Setoid (Slot n ⊕ Slot k)}

theorem exists_same_right (h : SlotMatching p) (j : J) (x : Fin (n j)) :
    ∃ y : Fin (k j), p.r (.inl ⟨j, x⟩) (.inr ⟨j, y⟩) := by
  obtain ⟨⟨j', y⟩, hy⟩ := h.toRight ⟨j, x⟩
  have he : j = j' := h.color _ _ hy
  subst j'
  exact ⟨y, hy⟩

theorem exists_same_left (h : SlotMatching p) (j : J) (y : Fin (k j)) :
    ∃ x : Fin (n j), p.r (.inl ⟨j, x⟩) (.inr ⟨j, y⟩) := by
  obtain ⟨⟨j', x⟩, hx⟩ := h.toLeft ⟨j, y⟩
  have he : j' = j := h.color _ _ hx
  subst j'
  exact ⟨x, hx⟩

def localEquiv (h : SlotMatching p) (j : J) : Fin (n j) ≃ Fin (k j) where
  toFun x := (h.exists_same_right j x).choose
  invFun y := (h.exists_same_left j y).choose
  left_inv x := by
    have hr := (h.exists_same_right j x).choose_spec
    have hl := (h.exists_same_left j (h.exists_same_right j x).choose).choose_spec
    exact eq_of_heq (Sigma.mk.inj (h.left _ _ (p.trans' hl (p.symm' hr)))).2
  right_inv y := by
    have hl := (h.exists_same_left j y).choose_spec
    have hr := (h.exists_same_right j (h.exists_same_left j y).choose).choose_spec
    exact eq_of_heq (Sigma.mk.inj (h.right _ _ (p.trans' (p.symm' hr) hl))).2

theorem localEquiv_spec (h : SlotMatching p) (i : Slot n) :
    p.r (.inl i) (.inr (Equiv.sigmaCongrRight h.localEquiv i)) :=
  (h.exists_same_right i.1 i.2).choose_spec

theorem sizes_eq (h : SlotMatching p) : n = k := by
  funext j
  simpa using Fintype.card_congr (h.localEquiv j)

def ofEquivs (e : ∀ j, Fin (n j) ≃ Fin (k j)) :
    {p : Setoid (Slot n ⊕ Slot k) // SlotMatching p} := by
  let E : Slot n ≃ Slot k := Equiv.sigmaCongrRight e
  refine ⟨Setoid.ker (Sum.elim E id), ?_⟩
  exact ⟨fun _ _ he => E.injective he, fun _ _ he => he,
    fun i => ⟨E i, rfl⟩, fun j => ⟨E.symm j, E.apply_symm_apply j⟩,
    fun i j he => congrArg Sigma.fst (show E i = j from he)⟩

def equiv (n k : J → ℕ) :
    {p : Setoid (Slot n ⊕ Slot k) // SlotMatching p} ≃ (∀ j, Fin (n j) ≃ Fin (k j)) where
  toFun u := u.property.localEquiv
  invFun := ofEquivs
  left_inv u := by
    let h := u.property
    let E : Slot n ≃ Slot k := Equiv.sigmaCongrRight h.localEquiv
    let f : Slot n ⊕ Slot k → Slot k := Sum.elim E id
    have hf (i : Slot n ⊕ Slot k) : u.val.r i (.inr (f i)) := by
      cases i with
      | inl i => exact h.localEquiv_spec i
      | inr j => exact u.val.refl' (.inr j)
    apply Subtype.ext
    change Setoid.ker f = u.val
    apply Setoid.ext
    intro i j
    rw [Setoid.ker_def]
    constructor
    · intro he
      exact u.val.trans' (he ▸ hf i : u.val.r i (.inr (f j))) (u.val.symm' (hf j))
    · intro hij
      exact h.right _ _ (u.val.trans' (u.val.symm' (hf i)) (u.val.trans' hij (hf j)))
  right_inv e := by
    funext j
    apply Equiv.ext
    intro x
    have he := (ofEquivs e).property.localEquiv_spec ⟨j, x⟩
    change (⟨j, e j x⟩ : Slot k) = ⟨j, (ofEquivs e).property.localEquiv j x⟩ at he
    exact eq_of_heq (Sigma.mk.inj he.symm).2

end SlotMatching

open scoped PatternSplit

theorem card_slotMatching [Fintype J] (n k : J → ℕ) :
    #{p : Setoid (Slot n ⊕ Slot k) | SlotMatching p} =
      if n = k then ∏ j, (n j).factorial else 0 := by
  rw [← Fintype.card_subtype, Fintype.card_congr (SlotMatching.equiv n k)]
  by_cases he : n = k
  · subst k
    rw [ite_eq_left rfl, Fintype.card_pi]
    exact prod_congr rfl fun j _ => by
      simpa using Fintype.card_equiv (Equiv.refl (Fin (n j)))
  · rw [ite_eq_right he]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun e =>
      he (funext fun j => by simpa using Fintype.card_congr (e j))⟩

end PrimeGapChains
