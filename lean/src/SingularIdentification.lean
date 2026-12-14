import HFactor
import SingularTail

open Finset
noncomputable section
namespace PrimeGapChains
open EulerExpansion LocalFactors

variable {ι : Type*} [Fintype ι] {s : ℕ} {a : Fin s → ℕ} {b : ι → ℕ} {m : Option ℕ}

/-- The mark, if present, is an extra distinct shift. Coordinates may repeat. -/
structure EnumeratesShifts (a : Fin s → ℕ) (b : ι → ℕ) (m : Option ℕ) : Prop where
  inj : Function.Injective a
  fresh : ∀ x ∈ m, ∀ i, b i ≠ x
  covers : univ.image a = univ.image b ∪ m.toFinset

theorem EnumeratesShifts.card (h : EnumeratesShifts a b m) :
    s = (univ.image b).card + m.toFinset.card := by
  have hd : Disjoint (univ.image b) m.toFinset := by
    rw [disjoint_left]
    intro x hx hm
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    exact h.fresh x (by simpa using hm) i hi
  rw [← card_union_of_disjoint hd, ← h.covers, card_image_of_injective _ h.inj]
  simp

theorem EnumeratesShifts.residues (h : EnumeratesShifts a b m) {p : ℕ} (hp : p.Prime) :
    (univ.image (fun i => (⟨a i % p, Nat.mod_lt _ hp.pos⟩ : Fin p))).card =
      (univ.image (fun i => b i % p) ∪ excluded m p).card := by
  rw [← card_image_of_injective _ (Fin.val_injective (n := p)), image_image]
  change (univ.image (fun i => a i % p)).card = _
  have he := congrArg (Finset.image (fun x : ℕ => x % p)) h.covers
  rw [image_union, image_image, image_image] at he
  simp only [Function.comp_def] at he
  rw [he]
  cases m <;> simp [excluded]

variable [DecidableEq ι]

theorem Hfactor_zero (h : EnumeratesShifts a b m) {p : ℕ} (hp : p.Prime) :
    Hfactor b m (fun _ => 0) p = (singularTerm a p : ℂ) := by
  have hD : (excluded m p).card < p := by
    cases m <;> simp [excluded, hp.pos, hp.one_lt]
  have hp₀ : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp₁ : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  rw [Hfactor, weight_zero, P_zero _ _ _ hD, B_zero _ _ _ hp.two_le,
    singularTerm, dite_eq_left hp, singularFactor, h.residues hp]
  push_cast
  have hn := h.card
  cases m <;> simp only [Option.toFinset_none, Option.toFinset_some, card_empty,
    card_singleton, Nat.add_zero] at hn <;>
    rw [hn] <;> simp only [excluded, card_empty, card_singleton, Nat.cast_zero,
      Nat.cast_one, sub_zero, pow_succ] <;> field_simp

theorem Hproduct_zero (h : EnumeratesShifts a b m) :
    Hproduct b m (fun _ => 0) = (singularSeries a : ℂ) := by
  have hs : Function.mulSupport (singularTerm a) ⊆ {p : ℕ | p.Prime} := by
    intro p hp
    by_contra hn
    exact hp (dite_eq_right hn)
  have hr := (hasProd_subtype_iff_of_mulSupport_subset hs).mpr (singularSeries_hasProd h.inj)
  have hc := hr.map Complex.ofRealHom Complex.continuous_ofReal
  have he : (fun p : Nat.Primes => Hfactor b m (fun _ => 0) p.val) =
      (fun p : Nat.Primes => (singularTerm a p.val : ℂ)) :=
    funext fun p => Hfactor_zero h p.property
  rw [Hproduct, he]
  exact hc.tprod_eq

end PrimeGapChains
