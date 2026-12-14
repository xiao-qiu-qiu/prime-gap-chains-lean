import PatternSplit

open Finset Function
open scoped Classical
noncomputable section
namespace PrimeGapChains.PatternSplit

variable {I A κ : Type*}

def extend (A : Type*) (p : Setoid I) : Setoid (I ⊕ A) :=
  Setoid.ker (Sum.map (Quotient.mk p) id)

def base (p : Setoid (I ⊕ A)) : Setoid I := Setoid.comap Sum.inl p

def Fresh (p : Setoid (I ⊕ A)) : Prop :=
  (∀ i a, ¬p.r (.inl i) (.inr a)) ∧ (∀ a b, p.r (.inr a) (.inr b) → a = b)

@[simp] theorem extend_left (p : Setoid I) (i j : I) :
    (extend A p).r (.inl i) (.inl j) ↔ p.r i j := by
  change (Sum.inl (Quotient.mk p i) : Quotient p ⊕ A) = .inl (Quotient.mk p j) ↔ _
  rw [Sum.inl.injEq, Quotient.eq]

@[simp] theorem extend_right (p : Setoid I) (a b : A) :
    (extend A p).r (.inr a) (.inr b) ↔ a = b := by
  change (Sum.inr a : Quotient p ⊕ A) = .inr b ↔ _
  exact Sum.inr.injEq _ _ |>.to_iff

@[simp] theorem extend_ne (p : Setoid I) (i : I) (a : A) :
    ¬(extend A p).r (.inl i) (.inr a) := by
  change (Sum.inl (Quotient.mk p i) : Quotient p ⊕ A) ≠ .inr a
  exact Sum.inl_ne_inr

@[simp] theorem extend_ne' (p : Setoid I) (a : A) (i : I) :
    ¬(extend A p).r (.inr a) (.inl i) := fun h => extend_ne p i a ((extend A p).symm' h)

@[simp] theorem extend_fresh (A : Type*) (p : Setoid I) : Fresh (extend A p) :=
  ⟨extend_ne p, fun a b => (extend_right p a b).mp⟩

@[simp] theorem base_extend (A : Type*) (p : Setoid I) : base (extend A p) = p :=
  Setoid.ext fun i j => extend_left p i j

theorem Fresh.extend_base {p : Setoid (I ⊕ A)} (h : Fresh p) : extend A (base p) = p := by
  apply Setoid.ext
  rintro (i|a) (j|b)
  · exact extend_left _ _ _
  · simp [h.1]
  · exact iff_of_false (extend_ne' _ _ _) (fun he => h.1 j a (p.symm' he))
  · rw [extend_right]
    exact ⟨fun he => he ▸ p.refl' _, h.2 a b⟩

theorem preserves_extend (p : Setoid I) (color : I → κ) (aux : A → κ) :
    Preserves (Sum.elim color aux) (extend A p) ↔ Preserves color p := by
  refine ⟨fun h i j hij => h (.inl i) (.inl j) ((extend_left p i j).mpr hij), ?_⟩
  rintro h (i|a) (j|b) he
  · exact h _ _ ((extend_left p i j).mp he)
  · exact (extend_ne p _ _ he).elim
  · exact (extend_ne' p _ _ he).elim
  · rw [(extend_right p a b).mp he]

variable [Fintype I] [Fintype A]

theorem sum_fresh (P : Setoid I → Prop) (color : I → κ) (aux : A → κ)
    (f : Setoid (I ⊕ A) → ℝ) :
    (∑ q : Setoid (I ⊕ A) with (Fresh q ∧ P (base q)) ∧ Preserves (Sum.elim color aux) q,
        f q) =
      ∑ p : Setoid I with P p ∧ Preserves color p, f (extend A p) := by
  refine sum_bij' (fun q _ => base q) (fun p _ => extend A p) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨_,⟨h, hp⟩, hc⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_univ _, hp, (preserves_extend _ _ aux).mp (h.extend_base.symm ▸ hc)⟩
  · intro p hp
    obtain ⟨_, h, hc⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_univ _, ⟨extend_fresh _ _, by simpa using h⟩,
      (preserves_extend _ _ _).mpr hc⟩
  · exact fun _ h => (mem_filter.mp h).2.1.1.extend_base
  · exact fun _ _ => base_extend _ _
  · exact fun _ h => (congrArg f (mem_filter.mp h).2.1.1.extend_base).symm

theorem label_prod {D : Type*} [Fintype D] {p : Setoid I} (color : I → κ)
    (ξ : κ → ℝ) (hc : Preserves color p) (g : D → I)
    (hg : ∀ x y, p.r (g x) (g y) → x = y) (hs : ∀ i, ∃ x, p.r (g x) i) :
    (∏ y : Labels p, ξ (color (repr p y))) = ∏ x : D, ξ (color (g x)) := by
  let f := label p ∘ g
  have hbi : Bijective f := by
    refine ⟨fun x y e => hg x y ((label_eq_iff p).mp e), ?_⟩
    intro y
    obtain ⟨x,hx⟩ := hs (repr p y)
    exact ⟨x, ((label_eq_iff p).mpr hx).trans (label_repr p y)⟩
  symm
  refine Fintype.prod_equiv (Equiv.ofBijective f hbi) _ _ fun x => ?_
  exact congrArg ξ (hc _ _ ((label_eq_iff p).mp (label_repr p (f x)).symm))

theorem extend_label_prod (p : Setoid I) (color : I → κ) (aux : A → κ) (ξ : κ → ℝ)
    (hc : Preserves color p) :
    (∏ y : Labels (extend A p), ξ (Sum.elim color aux (repr (extend A p) y))) =
      (∏ y : Labels p, ξ (color (repr p y))) * ∏ a : A, ξ (aux a) := by
  let g : Labels p ⊕ A → I ⊕ A := Sum.map (repr p) id
  have hg : ∀ x y, (extend A p).r (g x) (g y) → x = y := by
    rintro (x|a) (y|b) h
    · have he := (label_eq_iff p).mpr ((extend_left p _ _).mp h)
      simp only [label_repr] at he
      exact congrArg Sum.inl he
    · exact (extend_ne p _ _ h).elim
    · exact (extend_ne' p _ _ h).elim
    · exact congrArg Sum.inr ((extend_right p a b).mp h)
  have hs : ∀ i, ∃ x, (extend A p).r (g x) i := by
    rintro (i|a)
    · exact ⟨.inl (label p i), (extend_left p _ _).mpr
        ((label_eq_iff p).mp (label_repr p _))⟩
    · exact ⟨.inr a, (extend_right p _ _).mpr rfl⟩
  rw [label_prod _ ξ ((preserves_extend _ _ _).mpr hc) g hg hs, Fintype.prod_sum_type]
  rfl

end PrimeGapChains.PatternSplit
