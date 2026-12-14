import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local Euler factors for the mixed moment. `w S` stands for `p^(-z_S)`. -/

noncomputable section

namespace PrimeGapChains.LocalFactors

open Finset

variable {ι α β : Type*} [DecidableEq ι] [DecidableEq α] [DecidableEq β]

def parts (s : Finset ι) : Finset (Finset ι) := s.powerset.erase ∅

theorem mem_parts {S s : Finset ι} : S ∈ parts s ↔ S.Nonempty ∧ S ⊆ s := by
  simp [parts, nonempty_iff_ne_empty]

theorem fiber_sign_sum {R : Type*} [CommRing R] {s : Finset ι} (hs : s.Nonempty) :
    ∑ S ∈ parts s, (-1 : R) ^ S.card = -1 := by
  have h := prod_one_add (f := fun _ : ι => (-1 : R)) s
  simp only [add_neg_cancel, prod_const, zero_pow (card_pos.mpr hs).ne'] at h
  rw [← add_left_inj (1 : R), neg_add_cancel]
  simpa [parts] using (sum_erase_add _ (fun S : Finset ι => (-1 : R) ^ S.card)
    (show ∅ ∈ s.powerset by simp)).trans h.symm

/-- `D` is the set of excluded residue classes, empty or a singleton in the mixed moment. -/
def admissible (Γ : Finset ι) (b : ι → α) (D : Finset α) : Finset (Finset ι) :=
  (Γ.image b \ D).biUnion fun r => parts (Γ.filter fun i => b i = r)

theorem mem_admissible {Γ : Finset ι} {b : ι → α} {D : Finset α} {S : Finset ι} :
    S ∈ admissible Γ b D ↔ S.Nonempty ∧ S ⊆ Γ ∧ ∃ r ∉ D, ∀ i ∈ S, b i = r := by
  simp only [admissible, mem_biUnion, mem_sdiff, mem_parts]
  constructor
  · rintro ⟨r, ⟨_, hr⟩, hn, hs⟩
    exact ⟨hn, hs.trans (filter_subset _ _), r, hr, fun i hi => (mem_filter.mp (hs hi)).2⟩
  · rintro ⟨hn, hs, r, hr, heq⟩
    obtain ⟨i, hi⟩ := hn
    exact ⟨r, ⟨mem_image.mpr ⟨i, hs hi, heq i hi⟩, hr⟩, ⟨i, hi⟩,
      fun j hj => mem_filter.mpr ⟨hs hj, heq j hj⟩⟩

private theorem separate (Γ : Finset ι) (b : ι → α) (D : Finset α) :
    (↑(Γ.image b \ D) : Set α).PairwiseDisjoint
      (fun r => parts (Γ.filter fun i => b i = r)) := by
  intro r _ s _ hrs
  apply disjoint_left.mpr
  intro S hr hs
  obtain ⟨⟨i, hi⟩, hr'⟩ := mem_parts.mp hr
  exact hrs ((mem_filter.mp (hr' hi)).2.symm.trans (mem_filter.mp ((mem_parts.mp hs).2 hi)).2)

theorem sum_by_residue {R : Type*} [AddCommMonoid R] (Γ : Finset ι) (b : ι → α)
    (D : Finset α) (f : Finset ι → R) :
    ∑ S ∈ admissible Γ b D, f S =
    ∑ r ∈ Γ.image b \ D, ∑ S ∈ parts (Γ.filter fun i => b i = r), f S :=
  sum_biUnion (separate Γ b D)

theorem admissible_sign_sum {R : Type*} [CommRing R] (Γ : Finset ι) (b : ι → α) (D : Finset α) :
    ∑ S ∈ admissible Γ b D, (-1 : R) ^ S.card = -((Γ.image b \ D).card : R) := by
  rw [sum_by_residue]
  have h (r : α) (hr : r ∈ Γ.image b \ D) :
      ∑ S ∈ parts (Γ.filter fun i => b i = r), (-1 : R) ^ S.card = -1 := by
    obtain ⟨i, hi, he⟩ := mem_image.mp (mem_sdiff.mp hr).1
    exact fiber_sign_sum ⟨i, mem_filter.mpr ⟨hi, he⟩⟩
  rw [sum_congr rfl h]
  simp

theorem no_collision {Γ : Finset ι} {b : ι → α} {f : α → β} {D : Finset β}
    (hinj : Set.InjOn f ↑(Γ.image b)) (havoid : ∀ i ∈ Γ, f (b i) ∉ D) :
    admissible Γ (f ∘ b) D = admissible Γ b ∅ := by
  ext S
  rw [mem_admissible, mem_admissible]
  constructor
  · rintro ⟨hn, hs, r, _, he⟩
    obtain ⟨i, hi⟩ := hn
    exact ⟨⟨i, hi⟩, hs, b i, notMem_empty _, fun j hj => hinj (mem_image_of_mem b (hs hj))
      (mem_image_of_mem b (hs hi)) ((he j hj).trans (he i hi).symm)⟩
  · rintro ⟨hn, hs, r, _, he⟩
    obtain ⟨i, hi⟩ := hn
    exact ⟨⟨i, hi⟩, hs, f (b i), havoid i (hs hi),
      fun j hj => congrArg f ((he j hj).trans (he i hi).symm)⟩

def P (p : ℕ) (Γ : Finset ι) (b : ι → α) (D : Finset α) (w : Finset ι → ℂ) : ℂ :=
  1 + (∑ S ∈ admissible Γ b D, (-1 : ℂ) ^ S.card * w S) / (p - (D.card : ℂ))

def B (p : ℕ) (Γ : Finset ι) (b : ι → α) (w : Finset ι → ℂ) : ℂ :=
  ∏ S ∈ admissible Γ b ∅, (1 - w S / p) ^ (-((-1 : ℤ) ^ S.card))

theorem P_zero {p : ℕ} (Γ : Finset ι) (b : ι → α) (D : Finset α) (hp : D.card < p) :
    P p Γ b D (fun _ => 1) = ((p : ℂ) - (Γ.image b ∪ D).card) / (p - (D.card : ℂ)) := by
  have hne : (p : ℂ) - D.card ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne')
  have hc : (Γ.image b \ D).card + D.card = (Γ.image b ∪ D).card := by
    rw [← card_union_of_disjoint sdiff_disjoint, sdiff_union_self_eq_union]
  simp only [P, mul_one, admissible_sign_sum, ← hc, Nat.cast_add]
  field_simp
  ring

private theorem zpow_product {x : ℂ} (hx : x ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ f i = x ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha, sum_insert ha, zpow_add₀ hx, ih]

theorem B_zero (p : ℕ) (Γ : Finset ι) (b : ι → α) (hp : 2 ≤ p) :
    B p Γ b (fun _ => 1) = (1 - 1 / (p : ℂ)) ^ (Γ.image b).card := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hne : (1 : ℂ) - 1 / p ≠ 0 := by
    rw [sub_ne_zero, ne_eq, eq_div_iff hp', one_mul]
    exact_mod_cast (by omega : p ≠ 1)
  unfold B
  rw [zpow_product hne, sum_neg_distrib, admissible_sign_sum]
  simp

theorem P_no_collision {Γ : Finset ι} {b : ι → α} {f : α → β} {D : Finset β}
    (hinj : Set.InjOn f ↑(Γ.image b)) (havoid : ∀ i ∈ Γ, f (b i) ∉ D)
    (p : ℕ) (w : Finset ι → ℂ) :
    P p Γ (f ∘ b) D w = 1 + ∑ S ∈ admissible Γ b ∅,
      (-1 : ℂ) ^ S.card * (w S / (p - (D.card : ℂ))) := by
  rw [P, no_collision hinj havoid, div_eq_mul_inv, sum_mul]
  simp only [div_eq_mul_inv, mul_assoc]

/-- First-order cancellation in a finite product. Each new factor contributes its own
quadratic error plus its linear correction times the preceding sum. -/
theorem cancellation_bound (s : Finset ι) (a q : ι → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 2 * t) (hq : ∀ i ∈ s, ‖q i‖ ≤ 2)
    (hd : ∀ i ∈ s, ‖q i - 1‖ ≤ 2 * t)
    (he : ∀ i ∈ s, ‖(1 + a i) * q i - 1‖ ≤ 5 * t ^ 2) :
    ‖(1 + ∑ i ∈ s, a i) * (∏ i ∈ s, q i) - 1‖ ≤ 5 * s.card * 2 ^ s.card * t ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : s ⊆ insert i s := subset_insert _ _
    have hsum : ‖∑ j ∈ s, a j‖ ≤ s.card * (2 * t) := by
      simpa using norm_sum_le_of_le s (fun j hj => ha j (hs hj))
    have hprod : ‖∏ j ∈ s, q j‖ ≤ 2 ^ s.card := by
      refine (Finset.norm_prod_le s q).trans ?_
      simpa using prod_le_prod₀ (fun j _ => norm_nonneg (q j)) (fun j hj => hq j (hs hj))
    have ho := ih (fun j hj => ha j (hs hj)) (fun j hj => hq j (hs hj))
      (fun j hj => hd j (hs hj)) (fun j hj => he j (hs hj))
    have hnew : ‖(1 + a i) * q i - 1 + (∑ j ∈ s, a j) * (q i - 1)‖ ≤
        5 * t ^ 2 + s.card * (2 * t) * (2 * t) := by
      refine (norm_add_le _ _).trans (add_le_add (he i (mem_insert_self ..)) ?_)
      rw [norm_mul]
      exact mul_le_mul hsum (hd i (mem_insert_self ..)) (norm_nonneg _) (by positivity)
    rw [sum_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, pow_succ]
    have heq (x y : ℂ) : (1 + (a i + x)) * (q i * y) - 1 =
        ((1 + x) * y - 1) + ((1 + a i) * q i - 1 + x * (q i - 1)) * y := by ring
    rw [heq]
    have hb := mul_le_mul hnew hprod (norm_nonneg _) (by positivity)
    rw [← norm_mul] at hb
    refine (norm_add_le _ _).trans ((add_le_add ho hb).trans ?_)
    nlinarith only [show 0 ≤ ((s.card : ℝ) + 5) * 2 ^ s.card * t ^ 2 by positivity]

private theorem signed_factor {u v : ℂ} {t : ℝ} (ht : t ≤ 1 / 2) (hu : ‖u‖ ≤ t)
    (hv : ‖v‖ ≤ 2 * t) (hd : ‖v - u‖ ≤ 2 * t ^ 2) (n : ℕ) :
    let a := (-1 : ℂ) ^ n * v
    let q := (1 - u) ^ ((-1 : ℤ) ^ n)
    ‖a‖ ≤ 2 * t ∧ ‖q‖ ≤ 2 ∧ ‖q - 1‖ ≤ 2 * t ∧ ‖(1 + a) * q - 1‖ ≤ 5 * t ^ 2 := by
  have ht0 := (norm_nonneg _).trans hu
  have hupper : ‖1 - u‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  dsimp only
  rcases neg_one_pow_eq_or ℤ n with h | h
  · have h' : (-1 : ℂ) ^ n = 1 := by exact_mod_cast h
    rw [h, h', one_mul, zpow_one]
    refine ⟨hv, hupper, ?_, ?_⟩
    · rw [sub_right_comm, sub_self, zero_sub, norm_neg]
      linarith
    · rw [show (1 + v) * (1 - u) - 1 = (v - u) - v * u by ring]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [mul_le_mul hv hu (norm_nonneg _) (by positivity)]
  · have h' : (-1 : ℂ) ^ n = -1 := by exact_mod_cast h
    rw [h, h', neg_one_mul, norm_neg, zpow_neg, zpow_one]
    have hlow : 1 / 2 ≤ ‖1 - u‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) u
      rw [norm_one] at hrev
      linarith
    have hne : 1 - u ≠ 0 := norm_pos_iff.mp (by linarith)
    have hinv : ‖(1 - u)⁻¹‖ ≤ 2 := by
      rw [norm_inv, inv_eq_one_div, div_le_iff₀ (by linarith : 0 < ‖1 - u‖)]
      linarith
    refine ⟨hv, hinv, ?_, ?_⟩
    · rw [show (1 - u)⁻¹ - 1 = u * (1 - u)⁻¹ by field_simp; ring, norm_mul]
      exact (mul_le_mul hu hinv (norm_nonneg _) ht0).trans_eq (mul_comm ..)
    · rw [show (1 + -v) * (1 - u)⁻¹ - 1 = -(v - u) * (1 - u)⁻¹ by field_simp; ring,
        norm_mul, norm_neg]
      nlinarith [mul_le_mul hd hinv (norm_nonneg _) (by positivity)]

private theorem scaled_weights {p d : ℕ} (hp : 2 ≤ p) (hd : d ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖w / (p : ℂ)‖ ≤ 1 / (p : ℝ) ∧ ‖w / (p - (d : ℂ))‖ ≤ 2 * (1 / (p : ℝ)) ∧
    ‖w / (p - (d : ℂ)) - w / p‖ ≤ 2 * (1 / (p : ℝ)) ^ 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast hd
  have hp0 : (0 : ℝ) < p := by linarith
  have hv : ‖w / (p - (d : ℂ))‖ ≤ 2 * (1 / (p : ℝ)) := by
    rw [norm_div, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast d,
      ← Complex.ofReal_sub, Complex.norm_of_nonneg (by linarith : (0 : ℝ) ≤ p - d)]
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) hp0]
    nlinarith
  refine ⟨?_, hv, ?_⟩
  · rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hw hp0.le
  · have hc : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hcd : (p : ℂ) - d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : p ≠ d))
    rw [show w / (p - (d : ℂ)) - w / p = w / (p - (d : ℂ)) * (d / (p : ℂ)) by
      field_simp; ring, norm_mul, norm_div (d : ℂ), Complex.norm_natCast, Complex.norm_natCast]
    exact (mul_le_mul hv (div_le_div_of_nonneg_right hd' hp0.le) (by positivity)
      (by positivity)).trans_eq (by ring)

theorem admissible_card_le (Γ : Finset ι) (b : ι → α) (D : Finset α) :
    (admissible Γ b D).card ≤ 2 ^ Γ.card := by
  rw [← card_powerset]
  exact card_le_card fun _ h => mem_powerset.mpr (mem_admissible.mp h).2.1

theorem B_ne_zero {Γ : Finset ι} {b : ι → α} {p : ℕ} (hp : 2 ≤ p) {w : Finset ι → ℂ}
    (hw : ∀ S ∈ admissible Γ b ∅, ‖w S‖ ≤ 1) : B p Γ b w ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro S hS
  apply zpow_ne_zero
  apply sub_ne_zero.mpr
  intro he
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  rw [eq_div_iff hp', one_mul] at he
  have h := hw S hS
  rw [← he, Complex.norm_natCast] at h
  linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp]

/-- The linear term of `P` is independent of the mark. -/
theorem P_first_order {Γ : Finset ι} {b : ι → α} {f : α → β} {D : Finset β}
    (hinj : Set.InjOn f ↑(Γ.image b)) (havoid : ∀ i ∈ Γ, f (b i) ∉ D)
    {p : ℕ} (hp : 2 ≤ p) (hd : D.card ≤ 1) {w : Finset ι → ℂ}
    (hw : ∀ S ∈ admissible Γ b ∅, ‖w S‖ ≤ 1) :
    ‖P p Γ (f ∘ b) D w - (1 + ∑ S ∈ admissible Γ b ∅, (-1 : ℂ) ^ S.card * (w S / p))‖ ≤
      2 ^ Γ.card * 2 / (p : ℝ) ^ 2 := by
  rw [P_no_collision hinj havoid, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  have h (S : Finset ι) (hS : S ∈ admissible Γ b ∅) :
      ‖(-1 : ℂ) ^ S.card * (w S / (p - (D.card : ℂ))) - (-1 : ℂ) ^ S.card * (w S / p)‖ ≤
        2 * (1 / (p : ℝ)) ^ 2 := by
    rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact (scaled_weights hp hd (hw S hS)).2.2
  refine (norm_sum_le_of_le _ h).trans ?_
  rw [sum_const, nsmul_eq_mul, div_pow, one_pow, ← mul_div_assoc, mul_one, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast admissible_card_le Γ b ∅) (by norm_num)) (by positivity)

/-- Uniform cancellation of all linear terms in `P / B` at a non-colliding prime.
The bound holds for arbitrary subset weights in the closed complex unit disk. -/
theorem quotient_bound {Γ : Finset ι} {b : ι → α} {f : α → β} {D : Finset β}
    (hinj : Set.InjOn f ↑(Γ.image b)) (havoid : ∀ i ∈ Γ, f (b i) ∉ D)
    {p : ℕ} (hp : 2 ≤ p) (hd : D.card ≤ 1) {w : Finset ι → ℂ}
    (hw : ∀ S ∈ admissible Γ b ∅, ‖w S‖ ≤ 1) :
    ‖P p Γ (f ∘ b) D w / B p Γ b w - 1‖ ≤
      5 * (2 : ℝ) ^ Γ.card * 2 ^ (2 ^ Γ.card : ℕ) / (p : ℝ) ^ 2 := by
  let s := admissible Γ b ∅
  let a (S : Finset ι) := (-1 : ℂ) ^ S.card * (w S / (p - (D.card : ℂ)))
  let q (S : Finset ι) := (1 - w S / p) ^ ((-1 : ℤ) ^ S.card)
  have ht : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  have h (S : Finset ι) (hS : S ∈ s) :=
    let hscale := scaled_weights hp hd (hw S hS)
    signed_factor ht hscale.1 hscale.2.1 hscale.2.2 S.card
  have hprod := cancellation_bound s a q (t := 1 / (p : ℝ)) (by positivity)
    (fun S hS => (h S hS).1) (fun S hS => (h S hS).2.1)
    (fun S hS => (h S hS).2.2.1) (fun S hS => (h S hS).2.2.2)
  have hB : (B p Γ b w)⁻¹ = ∏ S ∈ s, q S := by
    simp only [B, s, q, zpow_neg, prod_inv_distrib, inv_inv]
  rw [div_eq_mul_inv, hB, P_no_collision hinj havoid]
  refine hprod.trans ?_
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
  have hs : s.card ≤ 2 ^ Γ.card := admissible_card_le Γ b ∅
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by norm_num))
    (pow_le_pow_right₀ (by norm_num) hs) (by positivity) (by positivity)

def weight (p : ℕ) (z : ι → ℂ) (S : Finset ι) : ℂ := (p : ℂ) ^ (-(∑ i ∈ S, z i))

omit [DecidableEq ι] in
@[simp] theorem weight_zero (p : ℕ) : weight p (fun _ : ι => 0) = fun _ => 1 := by
  funext S
  simp [weight]

omit [DecidableEq ι] in
theorem weight_norm_le {Γ : Finset ι} {p : ℕ} (hp : 2 ≤ p) {z : ι → ℂ}
    (hz : ∀ i ∈ Γ, 0 ≤ (z i).re) {S : Finset ι} (hs : S ⊆ Γ) : ‖weight p z S‖ ≤ 1 := by
  rw [weight, Complex.norm_natCast_cpow_of_pos (by omega : 0 < p), Complex.neg_re,
    Complex.re_sum]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ p))
    (neg_nonpos.mpr (sum_nonneg fun i hi => hz i (hs hi)))

theorem quotient_bound_cpow {Γ : Finset ι} {b : ι → α} {f : α → β} {D : Finset β}
    (hinj : Set.InjOn f ↑(Γ.image b)) (havoid : ∀ i ∈ Γ, f (b i) ∉ D)
    {p : ℕ} (hp : 2 ≤ p) (hd : D.card ≤ 1) {z : ι → ℂ} (hz : ∀ i ∈ Γ, 0 ≤ (z i).re) :
    ‖P p Γ (f ∘ b) D (weight p z) / B p Γ b (weight p z) - 1‖ ≤
      5 * (2 : ℝ) ^ Γ.card * 2 ^ (2 ^ Γ.card : ℕ) / (p : ℝ) ^ 2 :=
  quotient_bound hinj havoid hp hd fun _ hS => weight_norm_le hp hz (mem_admissible.mp hS).2.1

end PrimeGapChains.LocalFactors
