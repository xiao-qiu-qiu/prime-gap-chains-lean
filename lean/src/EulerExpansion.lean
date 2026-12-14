import Congruences
import LocalFactors
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient

/-! The finite Euler expansion of the mixed-moment divisor sum. -/

open Finset ArithmeticFunction
open scoped Classical
noncomputable section

namespace PrimeGapChains.EulerExpansion

variable {ι : Type*} [DecidableEq ι] {P : Finset ℕ}

def selected (S : P → Finset ι) (p : ℕ) : Finset ι := if hp : p ∈ P then S ⟨p, hp⟩ else ∅

def support (S : P → Finset ι) (i : ι) : Finset ℕ := P.filter fun p => i ∈ selected S p

def decode (S : P → Finset ι) (i : ι) : ℕ := ∏ p ∈ support S i, p

def encode [Fintype ι] (P : Finset ℕ) (d : ι → ℕ) (p : P) : Finset ι := univ.filter fun i => p.val ∣ d i

variable (hP : ∀ p ∈ P, Nat.Prime p)

include hP in
theorem primeFactors_decode (S : P → Finset ι) (i : ι) :
    (decode S i).primeFactors = support S i :=
  Nat.primeFactors_prod fun p hp => hP p (mem_filter.mp hp).1

include hP in
theorem squarefree_decode (S : P → Finset ι) (i : ι) : Squarefree (decode S i) := by
  have h := Nat.squarefree_prod_primeFactors (decode S i)
  rw [primeFactors_decode hP] at h
  exact h

include hP in
theorem dvd_decode {p : ℕ} (hp : p.Prime) (S : P → Finset ι) (i : ι) :
    p ∣ decode S i ↔ i ∈ selected S p := by
  have hn := (squarefree_decode hP S i).ne_zero
  have h := primeFactors_decode hP S i
  have he : p ∈ (decode S i).primeFactors ↔ p ∈ support S i := by rw [h]
  rw [Nat.mem_primeFactors, support, mem_filter] at he
  by_cases hm : p ∈ P <;> simpa [hp, hn, hm, selected] using he

variable [Fintype ι]

include hP in
theorem encode_decode (S : P → Finset ι) : encode P (decode S) = S := by
  funext p
  ext i
  simp [encode, dvd_decode hP (hP p p.property), selected]

include hP in
theorem decode_encode {d : ι → ℕ} (hd : ∀ i, Squarefree (d i) ∧ (d i).primeFactors ⊆ P) :
    decode (encode P d) = d := by
  funext i
  have he : support (encode P d) i = (d i).primeFactors := by
    ext p
    rw [support, mem_filter]
    by_cases hp : p ∈ P
    · have hprime : p.Prime := hP p hp
      simp [selected, hp, encode, Nat.mem_primeFactors, hprime, (hd i).1.ne_zero]
    · exact iff_of_false (fun h => hp h.1) (fun h => hp ((hd i).2 h))
  rw [decode, he, Nat.prod_primeFactors_of_squarefree (hd i).1]

/-- A prime may occur in several coordinates. The empty subset omits it entirely. -/
def tupleEquiv (hP : ∀ p ∈ P, Nat.Prime p) :
    (P → Finset ι) ≃ {d : ι → ℕ // ∀ i, Squarefree (d i) ∧ (d i).primeFactors ⊆ P} where
  toFun S := ⟨decode S, fun i => ⟨squarefree_decode hP S i, by
    rw [primeFactors_decode hP]; exact filter_subset _ _⟩⟩
  invFun d := encode P d.val
  left_inv := encode_decode hP
  right_inv d := Subtype.ext (decode_encode hP d.property)

def tuples (P : Finset ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι → ℕ) :=
  univ.image (decode (P := P))

include hP in
theorem mem_tuples {d : ι → ℕ} : d ∈ tuples P ι ↔ ∀ i, Squarefree (d i) ∧ (d i).primeFactors ⊆ P := by
  rw [tuples, mem_image]
  constructor
  · rintro ⟨S, _, rfl⟩
    exact (tupleEquiv hP S).property
  · intro hd
    exact ⟨encode P d, mem_univ _, decode_encode hP hd⟩

theorem transpose_prod {R : Type*} [CommMonoid R] (S : P → Finset ι) (g : ℕ → ι → R) :
    (∏ i, ∏ p ∈ support S i, g p i) = ∏ p : P, ∏ i ∈ S p, g p.val i := by
  simp only [support, prod_filter]
  rw [prod_comm, prod_subtype P (fun p => Iff.rfl)]
  refine prod_congr rfl fun p _ => ?_
  simp only [selected, dite_eq_left p.property]
  exact prod_ite_mem_eq _ _

include hP in
theorem moebius_decode (S : P → Finset ι) :
    (∏ i, moebius (decode S i)) = ∏ p : P, (-1 : ℤ) ^ (S p).card := by
  have he (i : ι) : moebius (decode S i) = ∏ _p ∈ support S i, (-1 : ℤ) := by
    have hs := squarefree_decode hP S i
    rw [moebius_apply_of_squarefree hs,
      ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hs.ne_zero).mpr hs,
      cardDistinctFactors_eq_card_primeFactors, primeFactors_decode hP, prod_const]
  simp_rw [he]
  rw [transpose_prod S (fun _ _ => (-1 : ℤ))]
  simp

private theorem cpow_prod (T : Finset ℕ) (z : ℂ) :
    ((∏ p ∈ T, p : ℕ) : ℂ) ^ z = ∏ p ∈ T, (p : ℂ) ^ z := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [prod_insert hp, prod_insert hp, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih]

include hP in
theorem weight_decode (S : P → Finset ι) (z : ι → ℂ) :
    (∏ i, (decode S i : ℂ) ^ (-z i)) = ∏ p : P, LocalFactors.weight p.val z (S p) := by
  simp only [decode, cpow_prod]
  rw [transpose_prod S (fun p i => (p : ℂ) ^ (-z i))]
  refine prod_congr rfl fun p _ => ?_
  have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast (hP p p.property).ne_zero
  unfold LocalFactors.weight
  induction S p using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih => rw [prod_insert hi, sum_insert hi, neg_add, Complex.cpow_add _ _ hp, ih]

def excluded (m : Option ℕ) (p : ℕ) : Finset ℕ :=
  match m with
  | none => ∅
  | some a => {a % p}

def allowed (b : ι → ℕ) (m : Option ℕ) (p : ℕ) : Finset (Finset ι) :=
  insert ∅ (LocalFactors.admissible univ (fun i => b i % p) (excluded m p))

def compatible (d b : ι → ℕ) (m : Option ℕ) : Prop :=
  ShiftCompatible univ d b ∧ ∀ p : ℕ, p.Prime → ∀ i, p ∣ d i → b i % p ∉ excluded m p

omit [DecidableEq ι] in
theorem compatible_none (d b : ι → ℕ) : compatible d b none ↔ ShiftCompatible univ d b := by
  simp [compatible, excluded]

omit [DecidableEq ι] in
theorem compatible_some (d b : ι → ℕ) (a : ℕ) : compatible d b (some a) ↔ MarkCompatible univ d b a := by
  simp [compatible, excluded, MarkCompatible, Nat.ModEq, eq_comm]

private theorem allowed_iff (b : ι → ℕ) (m : Option ℕ) (p : ℕ) (S : Finset ι) :
    S ∈ allowed b m p ↔ ∀ i ∈ S, b i % p ∉ excluded m p ∧ ∀ j ∈ S, b i ≡ b j [MOD p] := by
  rw [allowed, mem_insert, LocalFactors.mem_admissible]
  constructor
  · rintro (rfl | ⟨_, _, r, hr, he⟩)
    · simp
    · intro i hi
      exact ⟨(he i hi).symm ▸ hr, fun j hj => (he i hi).trans (he j hj).symm⟩
  · intro h
    rcases S.eq_empty_or_nonempty with he | ⟨i, hi⟩
    · exact Or.inl he
    · exact Or.inr ⟨⟨i, hi⟩, subset_univ _, b i % p, (h i hi).1, fun j hj => (h j hj).2 i hi⟩

include hP in
theorem compatible_decode (S : P → Finset ι) (b : ι → ℕ) (m : Option ℕ) :
    compatible (decode S) b m ↔ ∀ p : P, S p ∈ allowed b m p := by
  have hm (p : P) (i : ι) : p.val ∣ decode S i ↔ i ∈ S p := by
    rw [dvd_decode hP (hP p p.property), selected, dite_eq_left p.property]
  constructor
  · rintro ⟨hshift, hmark⟩ p
    rw [allowed_iff]
    intro i hi
    exact ⟨hmark p (hP p p.property) i ((hm p i).mpr hi), fun j hj =>
      hshift p (hP p p.property) i (mem_univ _) ((hm p i).mpr hi) j (mem_univ _) ((hm p j).mpr hj)⟩
  · intro h
    have hlocal (p : ℕ) : selected S p ∈ allowed b m p := by
      unfold selected
      split
      · rename_i hp
        exact h ⟨p, hp⟩
      · exact mem_insert_self ..
    constructor
    · intro p hp i _ hi j _ hj
      exact ((allowed_iff _ _ _ _).mp (hlocal p) i ((dvd_decode hP hp S i).mp hi)).2 j
        ((dvd_decode hP hp S j).mp hj)
    · intro p hp i hi
      exact ((allowed_iff _ _ _ _).mp (hlocal p) i ((dvd_decode hP hp S i).mp hi)).1

include hP in
theorem lcm_primeFactors (S : P → Finset ι) :
    (univ.lcm (decode S)).primeFactors = P.filter fun p => selected S p ≠ ∅ := by
  have hq := tuple_lcm_squarefree (s := univ) (fun i _ => squarefree_decode hP S i)
  ext p
  rw [Nat.mem_primeFactors, mem_filter]
  constructor
  · rintro ⟨hp, hd, _⟩
    obtain ⟨i, _, hi⟩ := (prime_dvd_tuple_lcm_iff hp).mp hd
    have hm := (dvd_decode hP hp S i).mp hi
    refine ⟨?_, nonempty_iff_ne_empty.mp ⟨i, hm⟩⟩
    by_contra hn
    simp [selected, hn] at hm
  · rintro ⟨hp, hn⟩
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hn
    exact ⟨hP p hp, (prime_dvd_tuple_lcm_iff (hP p hp)).mpr
      ⟨i, mem_univ _, (dvd_decode hP (hP p hp) S i).mpr hi⟩, hq.ne_zero⟩

def denominator (m : Option ℕ) (q : ℕ) : ℕ :=
  match m with
  | none => q
  | some _ => q.totient

theorem denominator_eq_prod (m : Option ℕ) {q : ℕ} (hq : Squarefree q) :
    (denominator m q : ℂ) = ∏ p ∈ q.primeFactors, ((p : ℂ) - (excluded m p).card) := by
  cases m with
  | none =>
    simp [denominator, excluded]
    rw [← Nat.cast_prod (fun x => x) q.primeFactors, Nat.prod_primeFactors_of_squarefree hq]
  | some a =>
    rw [denominator, Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hq,
      Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero), one_mul, Nat.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    simp [excluded, Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le]

include hP in
theorem denominator_decode (S : P → Finset ι) (m : Option ℕ) :
    (denominator m (univ.lcm (decode S)) : ℂ) =
      ∏ p : P, if S p = ∅ then 1 else ((p.val : ℂ) - (excluded m p).card) := by
  rw [denominator_eq_prod m (tuple_lcm_squarefree (fun i _ => squarefree_decode hP S i)),
    lcm_primeFactors hP, prod_filter, prod_subtype P (fun p => Iff.rfl)]
  refine prod_congr rfl fun p _ => ?_
  simp [selected]

def density (d b : ι → ℕ) (m : Option ℕ) : ℂ :=
  if compatible d b m then (denominator m (univ.lcm d) : ℂ)⁻¹ else 0

def localDensity (b : ι → ℕ) (m : Option ℕ) (p : ℕ) (S : Finset ι) : ℂ :=
  if S ∈ allowed b m p then (if S = ∅ then 1 else ((p : ℂ) - (excluded m p).card))⁻¹ else 0

include hP in
theorem density_decode (S : P → Finset ι) (b : ι → ℕ) (m : Option ℕ) :
    density (decode S) b m = ∏ p : P, localDensity b m p (S p) := by
  rw [density, compatible_decode hP]
  split
  next h =>
    rw [denominator_decode hP, ← prod_inv_distrib]
    exact prod_congr rfl fun p _ => (ite_eq_left (h p)).symm
  next h =>
    obtain ⟨p, hp⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ p) (ite_eq_right hp)).symm

def localTerm (b : ι → ℕ) (m : Option ℕ) (z : ι → ℂ) (p : ℕ) (S : Finset ι) : ℂ :=
  localDensity b m p S * (-1 : ℂ) ^ S.card * LocalFactors.weight p z S

private theorem localTerm_empty (b : ι → ℕ) (m : Option ℕ) (z : ι → ℂ) (p : ℕ) :
    localTerm b m z p ∅ = 1 := by
  have h : ∅ ∈ allowed b m p := mem_insert_self ..
  simp [localTerm, localDensity, h, LocalFactors.weight]

theorem localTerm_sum (b : ι → ℕ) (m : Option ℕ) (z : ι → ℂ) (p : ℕ) :
    (∑ S : Finset ι, localTerm b m z p S) =
      LocalFactors.P p univ (fun i => b i % p) (excluded m p) (LocalFactors.weight p z) := by
  let A := LocalFactors.admissible univ (fun i => b i % p) (excluded m p)
  have hn : ∅ ∉ A := fun h => not_nonempty_empty (LocalFactors.mem_admissible.mp h).1
  have he : (∑ S : Finset ι, localTerm b m z p S) = ∑ S ∈ insert ∅ A, localTerm b m z p S := by
    symm
    refine sum_subset (subset_univ _) fun S _ hs => ?_
    have hs' : S ∉ allowed b m p := hs
    simp [localTerm, localDensity, hs']
  rw [he, sum_insert hn, LocalFactors.P]
  rw [localTerm_empty, div_eq_mul_inv, sum_mul]
  apply congrArg (fun x : ℂ => 1 + x)
  refine sum_congr rfl fun S hS => ?_
  have hmem : S ∈ allowed b m p := mem_insert_of_mem hS
  have hne := (LocalFactors.mem_admissible.mp hS).1.ne_empty
  rw [localTerm, localDensity, ite_eq_left hmem, ite_eq_right hne]
  ring

def term (d b : ι → ℕ) (m : Option ℕ) (z : ι → ℂ) : ℂ :=
  density d b m * (∏ i, (moebius (d i) : ℂ)) * ∏ i, (d i : ℂ) ^ (-z i)

include hP in
theorem term_decode (S : P → Finset ι) (b : ι → ℕ) (m : Option ℕ) (z : ι → ℂ) :
    term (decode S) b m z = ∏ p : P, localTerm b m z p (S p) := by
  have he : (∏ i, (moebius (decode S i) : ℂ)) = ∏ p : P, (-1 : ℂ) ^ (S p).card := by
    simpa using congrArg (fun n : ℤ => (n : ℂ)) (moebius_decode hP S)
  rw [term, density_decode hP, he, weight_decode hP, ← prod_mul_distrib, ← prod_mul_distrib]
  rfl

include hP in
/-- Finite Euler expansion with the actual lcm density and optional prime mark. -/
theorem finite_euler (b : ι → ℕ) (m : Option ℕ) (z : ι → ℂ) :
    (∑ d ∈ tuples P ι, term d b m z) = ∏ p : P,
      LocalFactors.P p.val univ (fun i => b i % p.val) (excluded m p) (LocalFactors.weight p.val z) := by
  have hi : Function.Injective (decode (P := P) (ι := ι)) :=
    Function.LeftInverse.injective (encode_decode hP)
  rw [tuples, sum_image hi.injOn]
  simp_rw [term_decode hP, ← localTerm_sum]
  exact (Fintype.prod_sum (κ := fun _ : P => Finset ι) (fun p => localTerm b m z p.val)).symm

end PrimeGapChains.EulerExpansion
