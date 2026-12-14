import Mathlib.Order.Setoid.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic

/-! Exact splitting by equality patterns of a finite tuple of shifts. -/

open Finset Function
open scoped Classical
noncomputable section
namespace PrimeGapChains.PatternSplit

variable {I : Type*} [Fintype I]

scoped instance patternFintype : Fintype (Setoid I) :=
  Fintype.ofInjective (fun p : Setoid I => p.r) fun p q h =>
    Setoid.ext fun i j => by rw [show p.r i j = q.r i j from congrFun (congrFun h i) j]

abbrev Labels (p : Setoid I) := Fin (Fintype.card (Quotient p))

def label (p : Setoid I) (i : I) : Labels p :=
  Fintype.equivFin (Quotient p) (Quotient.mk p i)

theorem label_surjective (p : Setoid I) : Surjective (label p) :=
  (Fintype.equivFin (Quotient p)).surjective.comp (Quotient.mk_surjective (s := p))

theorem label_eq_iff (p : Setoid I) {i j : I} : label p i = label p j ↔ p.r i j :=
  (Fintype.equivFin (Quotient p)).injective.eq_iff.trans Quotient.eq

def repr (p : Setoid I) : Labels p → I := surjInv (label_surjective p)

@[simp] theorem label_repr (p : Setoid I) (j : Labels p) : label p (repr p j) = j :=
  surjInv_eq (label_surjective p) j

theorem ker_label (p : Setoid I) {v : Labels p → ℕ} (hv : Injective v) :
    Setoid.ker (v ∘ label p) = p := by
  apply Setoid.ext
  intro i j
  exact hv.eq_iff.trans (label_eq_iff p)

theorem restrict_injective {p : Setoid I} {a : I → ℕ} (ha : Setoid.ker a = p) :
    Injective (a ∘ repr p) := by
  intro j k he
  have hr : p.r (repr p j) (repr p k) :=
    (congrArg (fun q : Setoid I => q.r (repr p j) (repr p k)) ha).mp he
  simpa only [label_repr] using (label_eq_iff p).mpr hr

theorem restrict_label {p : Setoid I} {a : I → ℕ} (ha : Setoid.ker a = p) (i : I) :
    a (repr p (label p i)) = a i := by
  have hr := (label_eq_iff p).mp (label_repr p (label p i))
  exact (show Setoid.ker a = p from ha).symm ▸ hr

theorem fiber_sum (S : I → Finset ℕ) (f : (I → ℕ) → ℝ) (p : Setoid I) :
    (∑ a ∈ Fintype.piFinset S with Setoid.ker a = p, f a) =
      ∑ v ∈ Fintype.piFinset (S ∘ repr p) with Injective v,
        if ∀ i, v (label p i) ∈ S i then f (v ∘ label p) else 0 := by
  rw [← sum_filter]
  refine sum_bij' (fun a _ => a ∘ repr p) (fun v _ => v ∘ label p) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha, hp⟩ := mem_filter.mp ha
    have hm := Fintype.mem_piFinset.mp ha
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
      (fun j => hm (repr p j)), restrict_injective hp⟩, ?_⟩
    intro i
    simpa only [comp_apply, restrict_label hp] using hm i
  · intro v hv
    obtain ⟨hv, hm⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hm, ker_label p (mem_filter.mp hv).2⟩
  · exact fun _ ha => funext (restrict_label (mem_filter.mp ha).2)
  · intro v _
    funext j
    simp
  · exact fun _ ha => congrArg f (funext (restrict_label (mem_filter.mp ha).2)).symm

theorem sum_patterns (S : I → Finset ℕ) (f : (I → ℕ) → ℝ) :
    (∑ a ∈ Fintype.piFinset S, f a) =
      ∑ p : Setoid I, ∑ v ∈ Fintype.piFinset (S ∘ repr p) with Injective v,
        if ∀ i, v (label p i) ∈ S i then f (v ∘ label p) else 0 := by
  rw [← sum_fiberwise _ Setoid.ker]
  exact sum_congr rfl fun p _ => fiber_sum S f p

theorem sum_patterns_filter (S : I → Finset ℕ) (f : (I → ℕ) → ℝ) (P : Setoid I → Prop) :
    (∑ a ∈ Fintype.piFinset S with P (Setoid.ker a), f a) =
      ∑ p : Setoid I with P p, ∑ v ∈ Fintype.piFinset (S ∘ repr p) with Injective v,
        if ∀ i, v (label p i) ∈ S i then f (v ∘ label p) else 0 := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter P) (g := Setoid.ker)
    (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩) f]
  refine sum_congr rfl fun p hp => ?_
  rw [← fiber_sum]
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ (mem_filter.mp hp).2⟩, h.2⟩⟩

variable {κ : Type*} {B : κ → Finset ℕ} {color : I → κ}

def Preserves (color : I → κ) (p : Setoid I) : Prop :=
  ∀ i j, p.r i j → color i = color j

/-- The membership guard is constant on a pattern in disjoint color classes. -/
theorem color_guard (hB : Pairwise (fun c d => Disjoint (B c) (B d))) (p : Setoid I)
    {v : Labels p → ℕ} (hv : v ∈ Fintype.piFinset ((B ∘ color) ∘ repr p)) :
    (∀ i, v (label p i) ∈ B (color i)) ↔ Preserves color p := by
  constructor
  · intro h i j hij
    by_contra hne
    exact disjoint_left.mp (hB hne) (h i) ((label_eq_iff p).mpr hij ▸ h j)
  · intro h i
    have hc := h _ _ ((label_eq_iff p).mp (label_repr p (label p i)))
    simpa only [comp_apply, hc] using Fintype.mem_piFinset.mp hv (label p i)

theorem colored_fiber_sum (hB : Pairwise (fun c d => Disjoint (B c) (B d)))
    (color : I → κ) (f : (I → ℕ) → ℝ) (p : Setoid I) :
    (∑ a ∈ Fintype.piFinset (B ∘ color) with Setoid.ker a = p, f a) =
      if Preserves color p then
        ∑ v ∈ Fintype.piFinset ((B ∘ color) ∘ repr p) with Injective v, f (v ∘ label p)
      else 0 := by
  rw [fiber_sum]
  by_cases h : Preserves color p
  · rw [ite_eq_left h]
    exact sum_congr rfl fun _ hv => ite_eq_left
      ((color_guard hB p (mem_filter.mp hv).1).mpr h)
  · rw [ite_eq_right h]
    exact sum_eq_zero fun _ hv => ite_eq_right
      (fun he => h ((color_guard hB p (mem_filter.mp hv).1).mp he))

theorem colored_sum_patterns_filter (hB : Pairwise (fun c d => Disjoint (B c) (B d)))
    (color : I → κ) (f : (I → ℕ) → ℝ) (P : Setoid I → Prop) :
    (∑ a ∈ Fintype.piFinset (B ∘ color) with P (Setoid.ker a), f a) =
      ∑ p : Setoid I with P p ∧ Preserves color p,
        ∑ v ∈ Fintype.piFinset ((B ∘ color) ∘ repr p) with Injective v, f (v ∘ label p) := by
  rw [sum_patterns_filter]
  conv_rhs => rw [← filter_filter, sum_filter]
  exact sum_congr rfl fun p _ => (fiber_sum (B ∘ color) f p).symm.trans
    (colored_fiber_sum hB color f p)

theorem colored_sum_patterns (hB : Pairwise (fun c d => Disjoint (B c) (B d)))
    (color : I → κ) (f : (I → ℕ) → ℝ) :
    (∑ a ∈ Fintype.piFinset (B ∘ color), f a) =
      ∑ p : Setoid I with Preserves color p,
        ∑ v ∈ Fintype.piFinset ((B ∘ color) ∘ repr p) with Injective v, f (v ∘ label p) := by
  simpa using colored_sum_patterns_filter hB color f (fun _ => True)

end PrimeGapChains.PatternSplit
