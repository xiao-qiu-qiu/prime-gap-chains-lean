import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite extraction of a positive proportion of good starts

The parameters in `finiteExtraction` are chosen in the order needed for the
weighted counts proposition. The bound on the second moment of the weights
may depend on the final tolerance. All expectations are uniform over `S`.
-/

open Finset
open scoped BigOperators

namespace PrimeGapChains

variable {Ω : Type*} {K : ℕ}

/-- The one-sided mass and bad-window bounds suffice for extraction. -/
structure MomentBounds (S : Finset Ω) (W : Ω → ℝ) (R : Fin K → Ω → ℕ) (R₀ : Ω → ℕ)
    (Λ : Fin K → ℝ) (κ η B : ℝ) : Prop where
  nonneg : ∀ x ∈ S, 0 ≤ W x
  mass : (𝔼 x ∈ S, W x) ≤ 1 + η
  weightSq : (𝔼 x ∈ S, W x ^ 2) ≤ B
  bad : (𝔼 x ∈ S, W x * R₀ x) ≤ η
  mean : ∀ i, |(𝔼 x ∈ S, W x * R i x) - Λ i| ≤ η
  factorial : ∀ i, (𝔼 x ∈ S, W x * R i x * ((R i x : ℝ) - 1)) ≤ κ * Λ i ^ 2 + η

namespace Extraction

noncomputable def target (κ : ℝ) (h : ℕ) : ℝ :=
  if h = 1 then 1 / κ else 1 / (2 * κ * h)

noncomputable def score (h r : ℕ) : ℝ :=
  if h = 1 then (if 0 < r then 1 else 0)
  else (r : ℝ) - (h : ℝ) / 2 * r * ((r : ℝ) - 1)

private theorem window_choice {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (h : ℕ) (hh : 0 < h) :
    ∃ L p q : ℝ, 0 < L ∧ 0 ≤ p ∧ 0 ≤ q ∧
      (∀ r : ℕ, p * r - q * (r : ℝ) ^ 2 ≤ score h r) ∧
      target κ h - ε ≤ p * L - q * (L + κ * L ^ 2) := by
  by_cases h₁ : h = 1
  · -- The tangent bound 2ar - a²r² ≤ 1_{r > 0} avoids division by an observed moment.
    let a := κ * ε
    have ha : 0 < a := mul_pos hκ hε
    refine ⟨1 / (κ * a), 2 * a, a ^ 2, by positivity, by positivity, by positivity, ?_, ?_⟩
    · intro r
      by_cases hr : 0 < r
      · simp only [score, h₁, ite_true, hr]
        nlinarith only [sq_nonneg (1 - a * r)]
      · simp [Nat.eq_zero_of_not_pos hr, score, h₁]
    · simp only [target, h₁, ite_true]
      apply le_of_eq
      dsimp [a]
      field_simp
      ring
  · refine ⟨1 / (κ * h), 1 + (h : ℝ) / 2, (h : ℝ) / 2,
      by positivity, by positivity, by positivity, ?_, ?_⟩
    · intro r
      simp only [score, h₁, ite_false]
      exact le_of_eq (by ring)
    · apply (sub_le_self _ hε.le).trans_eq
      simp only [target, h₁, ite_false]
      field_simp
      ring

variable {S : Finset Ω} {W : Ω → ℝ} {R : Fin K → Ω → ℕ} {R₀ : Ω → ℕ}
  {Λ : Fin K → ℝ} {κ η B : ℝ}

private theorem window_sq (H : MomentBounds S W R R₀ Λ κ η B) (i : Fin K) :
    (𝔼 x ∈ S, W x * (R i x : ℝ) ^ 2) ≤ Λ i + κ * Λ i ^ 2 + 2 * η := by
  calc
    _ = 𝔼 x ∈ S, (W x * R i x + W x * R i x * ((R i x : ℝ) - 1)) := by
      apply expect_congr rfl
      intros
      ring
    _ ≤ _ := by
      rw [expect_add_distrib]
      linarith only [(abs_le.mp (H.mean i)).2, H.factorial i]

private theorem window_lower (H : MomentBounds S W R R₀ Λ κ η B) (i : Fin K)
    {h : ℕ} {p q ε : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hscore : ∀ r : ℕ, p * r - q * (r : ℝ) ^ 2 ≤ score h r)
    (hmain : target κ h - ε ≤ p * Λ i - q * (Λ i + κ * Λ i ^ 2)) :
    target κ h - ε - (p + 2 * q) * η ≤ 𝔼 x ∈ S, W x * score h (R i x) := by
  calc
    _ ≤ p * (𝔼 x ∈ S, W x * R i x) - q * (𝔼 x ∈ S, W x * (R i x : ℝ) ^ 2) := by
      linarith only [hmain, mul_le_mul_of_nonneg_left (abs_le.mp (H.mean i)).1 hp,
        mul_le_mul_of_nonneg_left (window_sq H i) hq]
    _ ≤ _ := by
      rw [mul_expect, mul_expect, ← expect_sub_distrib]
      apply expect_le_expect
      intro x hx
      convert mul_le_mul_of_nonneg_left (hscore (R i x)) (H.nonneg x hx) using 1
      ring

private theorem total_sq (H : MomentBounds S W R R₀ Λ κ η B) (hη : η ≤ 1) :
    (𝔼 x ∈ S, W x * (∑ i, (R i x : ℝ)) ^ 2) ≤
      (K : ℝ) * ∑ i, (Λ i + κ * Λ i ^ 2 + 2) := by
  calc
    _ ≤ 𝔼 x ∈ S, (K : ℝ) * ∑ i, W x * (R i x : ℝ) ^ 2 := by
      apply expect_le_expect
      intro x hx
      have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin K)) (fun _ => (1 : ℝ))
        (fun i => (R i x : ℝ))
      simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at h
      rw [← mul_sum, mul_left_comm (K : ℝ)]
      exact mul_le_mul_of_nonneg_left h (H.nonneg x hx)
    _ ≤ _ := by
      rw [← mul_expect, expect_sum_comm]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
      exact sum_le_sum fun i _ => by linarith only [window_sq H i, hη]

private theorem weighted_good (H : MomentBounds S W R R₀ Λ κ η B)
    (Y : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] {k δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 < M) (hη : η ≤ δ ^ 2 / (2 * M))
    (hY : δ ≤ (𝔼 x ∈ S, W x * Y x) - k * (𝔼 x ∈ S, W x))
    (hR : (𝔼 x ∈ S, W x * (∑ i, (R i x : ℝ)) ^ 2) ≤ M)
    (hword : ∀ x ∈ S, Y x ≤ k + (if E x then ∑ i, (R i x : ℝ) else 0)) :
    δ ^ 2 / (2 * M) ≤ 𝔼 x ∈ S, W x * (if E x ∧ R₀ x = 0 then 1 else 0) := by
  let a := δ / M
  have ha : 0 < a := div_pos hδ hM
  have heq : 2 * a * δ - a ^ 2 * M = 2 * (δ ^ 2 / (2 * M)) := by
    dsimp [a]
    field_simp
    ring
  have hpoint : ∀ x ∈ S, 2 * a * (Y x - k) - a ^ 2 * (∑ i, (R i x : ℝ)) ^ 2 ≤
      (if E x ∧ R₀ x = 0 then (1 : ℝ) else 0) + R₀ x := by
    intro x hx
    have hw := hword x hx
    by_cases he : E x
    · simp only [he, ite_true] at hw
      have ht : 2 * a * (Y x - k) - a ^ 2 * (∑ i, (R i x : ℝ)) ^ 2 ≤ 1 := by
        nlinarith only [mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hw) ha.le,
          sq_nonneg (1 - a * ∑ i, (R i x : ℝ))]
      apply ht.trans
      by_cases hz : R₀ x = 0
      · simp [he, hz]
      · simp only [hz, and_false, ite_false, zero_add]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    · simp only [he, ite_false, add_zero] at hw
      simp only [he, false_and, ite_false, zero_add]
      exact (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr hw)).trans (by positivity))).trans (Nat.cast_nonneg _)
  have hbound : 2 * a * ((𝔼 x ∈ S, W x * Y x) - k * (𝔼 x ∈ S, W x)) -
      a ^ 2 * (𝔼 x ∈ S, W x * (∑ i, (R i x : ℝ)) ^ 2) ≤
      (𝔼 x ∈ S, W x * (if E x ∧ R₀ x = 0 then 1 else 0)) + (𝔼 x ∈ S, W x * R₀ x) := by
    rw [mul_expect S W k, ← expect_sub_distrib, mul_expect, mul_expect, ← expect_sub_distrib,
      ← expect_add_distrib]
    apply expect_le_expect
    intro x hx
    convert mul_le_mul_of_nonneg_left (hpoint x hx) (H.nonneg x hx) using 1 <;> ring
  linarith only [hbound, heq, hη, H.bad, mul_le_mul_of_nonneg_left hY (show 0 ≤ 2 * a by positivity),
    mul_le_mul_of_nonneg_left hR (sq_nonneg a)]

private theorem remove_weight (G : Ω → Prop) [DecidablePred G] {b : ℝ}
    (hB : 0 < B) (hb : 0 < b) (hsq : (𝔼 x ∈ S, W x ^ 2) ≤ B)
    (hmass : b ≤ 𝔼 x ∈ S, W x * (if G x then 1 else 0)) :
    b ^ 2 / B * S.card ≤ ((S.filter G).card : ℝ) := by
  let g := fun x => if G x then (1 : ℝ) else 0
  have hfreq : b ^ 2 / B ≤ 𝔼 x ∈ S, g x ^ 2 := by
    rw [div_le_iff₀ hB, mul_comm]
    exact (pow_le_pow_left₀ hb.le hmass 2).trans ((expect_mul_sq_le_sq_mul_sq S W g).trans
      (mul_le_mul_of_nonneg_right hsq (expect_nonneg fun _ _ => sq_nonneg _)))
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_left hfreq (Nat.cast_nonneg S.card)).trans_eq
  rw [card_mul_expect]
  simp [g]

end Extraction

open Extraction

/-- A strict excess over the threshold determines the window means and a
positive tolerance. For each subsequent weight bound `B`, the proportion `c`
works simultaneously for every finite sample satisfying the moment estimates
and the deterministic score inequality. -/
theorem finiteExtraction (Ω : Type*) (h : Fin K → ℕ) (hh : ∀ i, 0 < h i)
    {k κ : ℝ} (hk : 0 ≤ k) (hκ : 0 < κ) (hcrit : k < ∑ i, target κ (h i)) :
    ∃ Λ : Fin K → ℝ, (∀ i, 0 < Λ i) ∧ ∃ η : ℝ, 0 < η ∧
      ∀ B : ℝ, 0 < B → ∃ c : ℝ, 0 < c ∧
      ∀ (S : Finset Ω) (W : Ω → ℝ) (R : Fin K → Ω → ℕ) (R₀ : Ω → ℕ)
        (E : Ω → Prop) [DecidablePred E], MomentBounds S W R R₀ Λ κ η B →
        (∀ x ∈ S, ∑ i, score (h i) (R i x) ≤ k + (if E x then ∑ i, (R i x : ℝ) else 0)) →
        c * S.card ≤ ((S.filter (fun x => E x ∧ R₀ x = 0)).card : ℝ) := by
  let δ := ((∑ i, target κ (h i)) - k) / 3
  have hδ : 0 < δ := div_pos (sub_pos.mpr hcrit) (by norm_num)
  let ε := δ / (K + 1 : ℝ)
  have hε : 0 < ε := by positivity
  have hεK : (K : ℝ) * ε ≤ δ := by
    have he : ε * (K + 1 : ℝ) = δ := div_mul_cancel₀ δ (by positivity)
    linarith only [he, hε]
  choose Λ p q hΛ hp hq hs ht using fun i => window_choice hκ hε (h i) (hh i)
  let C := k + ∑ i, (p i + 2 * q i)
  have hC : 0 ≤ C := add_nonneg hk (sum_nonneg fun i _ =>
    add_nonneg (hp i) (mul_nonneg (by norm_num) (hq i)))
  let M := (K : ℝ) * (∑ i, (Λ i + κ * Λ i ^ 2 + 2)) + 1
  have hM : 0 < M := by
    have hsum : 0 ≤ ∑ i, (Λ i + κ * Λ i ^ 2 + 2) := by
      apply sum_nonneg
      intro i _
      have := hΛ i
      positivity
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hsum) zero_lt_one
  let b := δ ^ 2 / (2 * M)
  have hb : 0 < b := by positivity
  let η := min 1 (min (δ / (C + 1)) b)
  have hη : 0 < η := by positivity
  have hηC : C * η ≤ δ := by
    have hη' : η ≤ δ / (C + 1) := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [(le_div_iff₀ (by positivity : 0 < C + 1)).mp hη', hη]
  refine ⟨Λ, hΛ, η, hη, ?_⟩
  intro B hB
  refine ⟨b ^ 2 / B, by positivity, ?_⟩
  intro S W R R₀ E _ H hword
  apply remove_weight (fun x => E x ∧ R₀ x = 0) hB hb H.weightSq
  apply weighted_good H (fun x => ∑ i, score (h i) (R i x)) E hδ hM
    ((min_le_right _ _).trans (min_le_right _ _)) _ _ hword
  · have hlower := sum_le_sum (s := univ) fun i _ =>
      window_lower H i (hp i) (hq i) (hs i) (ht i)
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← sum_mul, ← expect_sum_comm] at hlower
    simp_rw [mul_sum]
    dsimp [C] at hηC
    have hgap : (∑ i, target κ (h i)) - k = 3 * δ := by dsimp [δ]; ring
    linarith only [hlower, hgap, hεK, hηC, mul_le_mul_of_nonneg_left H.mass hk]
  · exact (total_sq H (min_le_left _ _)).trans (le_add_of_nonneg_right zero_le_one)

end PrimeGapChains
