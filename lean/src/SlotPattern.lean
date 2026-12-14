import PairMatching
import FreshPattern
import SlotMatching

open Finset Function MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace PrimeGapChains
open PatternSplit

namespace SlotPattern

variable {J κ A P : Type*} {n k : J → ℕ}

abbrev Coords (n k : J → ℕ) (P : Type*) := (Slot n ⊕ P) ⊕ (Slot k ⊕ P)
abbrev Indices (n k : J → ℕ) (A : Type*) := (Slot n ⊕ Slot k) ⊕ A

def source (n k : J → ℕ) (e : P → A) : Coords n k P → Indices n k A :=
  Sum.elim (Sum.elim (fun i => .inl (.inl i)) (fun x => .inr (e x)))
    (Sum.elim (fun i => .inl (.inr i)) (fun x => .inr (e x)))

def tests {D : Type*} (n k : J → ℕ) (P : Type*) (G : J → D) (F : D) : Coords n k P → D :=
  Sum.elim (Sum.elim (fun i => G i.1) (fun _ => F))
    (Sum.elim (fun i => G i.1) (fun _ => F))

def colors (n k : J → ℕ) (color : J → κ) : Slot n ⊕ Slot k → κ :=
  Sum.elim (fun i => color i.1) (fun i => color i.1)

def separate (p : Setoid (Slot n ⊕ Slot k)) : Prop :=
  (∀ i j, p.r (.inl i) (.inl j) → i = j) ∧ (∀ i j, p.r (.inr i) (.inr j) → i = j)

theorem matching_good (color : J → κ) {p : Setoid (Slot n ⊕ Slot k)} (h : SlotMatching p) :
    separate p ∧ Preserves (colors n k color) p := by
  refine ⟨⟨h.left,h.right⟩,?_⟩
  rintro (i|i) (j|j) he
  · rw [h.left i j he]
  · exact congrArg color (h.color i j he)
  · exact congrArg color (h.color j i (p.symm' he)).symm
  · rw [h.right i j he]

variable [Fintype J] [Fintype A] [Fintype P]

def tags (p : Setoid (Slot n ⊕ Slot k)) (e : P → A) (x : Coords n k P) : ℕ :=
  (label (extend A p) (source n k e x)).val

variable {p : Setoid (Slot n ⊕ Slot k)} {e : P → A}

omit [Fintype P] in
theorem tags_eq (i j : Coords n k P) :
    tags p e i = tags p e j ↔ (extend A p).r (source n k e i) (source n k e j) :=
  Fin.val_injective.eq_iff.trans (label_eq_iff _)

omit [Fintype P] in
theorem two_lists (he : Injective e) (hp : separate p) : TwoLists (tags p e) := by
  constructor
  · rintro (i|i) (j|j) h <;> rw [tags_eq] at h
    · exact congrArg Sum.inl (hp.1 i j ((extend_left p _ _).mp h))
    · exact (extend_ne p _ _ h).elim
    · exact (extend_ne' p _ _ h).elim
    · exact congrArg Sum.inr (he ((extend_right p _ _).mp h))
  · rintro (i|i) (j|j) h <;> rw [tags_eq] at h
    · exact congrArg Sum.inl (hp.2 i j ((extend_left p _ _).mp h))
    · exact (extend_ne p _ _ h).elim
    · exact (extend_ne' p _ _ h).elim
    · exact congrArg Sum.inr (he ((extend_right p _ _).mp h))

variable [DecidableEq J] [DecidableEq P]
    {G : J → ℝ → ℝ} {F : ℝ → ℝ} {ρ : Coords n k P → ℝ}
    {Φ : SchwartzMap (Frequency (Coords n k P)) ℂ}

theorem matching_of_nonzero {color : J → κ}
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ t, 0 < t → deriv (G i) t * deriv (G j) t = 0)
    (he : Injective e) (hp : separate p) (hc : Preserves (colors n k color) p)
    (ht : TensorData (tests n k P G F) ρ)
    (hf : ∀ x, (tensorWeight (tests n k P G F) x : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x))
    (hn : poleConstant Φ (tags p e) ≠ 0) : SlotMatching p := by
  obtain ⟨hl,hr,hcross⟩ := (two_lists he hp).nonzero ht hf hn
  refine ⟨hp.1,hp.2,?_,?_,?_⟩
  · intro i
    obtain ⟨j|j,hj⟩ := hl (.inl i)
    · exact ⟨j,(extend_left p _ _).mp ((tags_eq _ _).mp hj)⟩
    · exact (extend_ne p _ _ ((tags_eq _ _).mp hj)).elim
  · intro j
    obtain ⟨i|i,hi⟩ := hr (.inl j)
    · exact ⟨i,(extend_left p _ _).mp ((tags_eq _ _).mp hi)⟩
    · exact (extend_ne' p _ _ ((tags_eq _ _).mp hi)).elim
  · intro i j hij
    by_contra hne
    have htag : tags p e (.inl (.inl i)) = tags p e (.inr (.inl j)) :=
      (tags_eq _ _).mpr ((extend_left p _ _).mpr hij)
    exact hcross _ _ htag (crossEnergy_zero (horth _ _ (hc _ _ hij) hne))

theorem pole_of_matching (he : Injective e) (hp : SlotMatching p)
    (ht : TensorData (tests n k P G F) ρ)
    (hf : ∀ x, (tensorWeight (tests n k P G F) x : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x)) :
    poleConstant Φ (tags p e) =
      (∏ i : Slot n, energy (G i.1)) * energy F ^ Fintype.card P := by
  have hl : ∀ i, ∃ j, tags p e (.inl i) = tags p e (.inr j) := by
    rintro (i|x)
    · obtain ⟨j,hj⟩ := hp.toRight i
      exact ⟨.inl j,(tags_eq _ _).mpr ((extend_left p _ _).mpr hj)⟩
    · exact ⟨.inr x,rfl⟩
  have hr : ∀ j, ∃ i, tags p e (.inl i) = tags p e (.inr j) := by
    rintro (j|x)
    · obtain ⟨i,hi⟩ := hp.toLeft j
      exact ⟨.inl i,(tags_eq _ _).mpr ((extend_left p _ _).mpr hi)⟩
    · exact ⟨.inr x,rfl⟩
  have hg : ∀ i j, tags p e (.inl i) = tags p e (.inr j) →
      tests n k P G F (.inl i) = tests n k P G F (.inr j) := by
    rintro (i|x) (j|y) h <;> rw [tags_eq] at h
    · exact congrArg G (hp.color i j ((extend_left p _ _).mp h))
    · exact (extend_ne p _ _ h).elim
    · exact (extend_ne' p _ _ h).elim
    · rfl
  rw [(two_lists he ⟨hp.left,hp.right⟩).value ht hf hl hr hg, Fintype.prod_sum_type]
  simp [tests]

end SlotPattern
end PrimeGapChains
