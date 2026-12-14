import CollisionTail
import SingularMean
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Convergence and uniform approximation of the singular series on distinct tuples. -/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace PrimeGapChains

variable {s p : ℕ} {a : Fin s → ℕ}

def singularTerm (a : Fin s → ℕ) (p : ℕ) : ℝ :=
  if hp : p.Prime then singularFactor (fun i => ⟨a i % p, Nat.mod_lt _ hp.pos⟩) else 1

def singularSeries (a : Fin s → ℕ) : ℝ := ∏' p, singularTerm a p

def singularTail (a : Fin s → ℕ) (y : ℝ) : ℝ :=
  ∏' p : ℕ, if y < (p : ℝ) then singularTerm a p else 1

def singularConstant (s : ℕ) : ℝ := 2 ^ s * ((s : ℝ) ^ 2 + s + 1)

theorem singularConstant_pos (s : ℕ) : 0 < singularConstant s := by
  unfold singularConstant
  positivity

private theorem binomial_remainder {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (n : ℕ) :
    |(1 - u) ^ n - (1 - n * u)| ≤ (n : ℝ) ^ 2 * u ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, show (1 - u) ^ n * (1 - u) - (1 - (n + 1 : ℝ) * u) =
      ((1 - u) ^ n - (1 - n * u)) * (1 - u) + n * u ^ 2 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hu'), abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * u ^ 2)]
    have h := mul_le_mul ih (sub_le_self 1 hu) (sub_nonneg.mpr hu') (by positivity)
    nlinarith only [h, show 0 ≤ ((n : ℝ) + 1) * u ^ 2 by positivity]

private theorem singularFactor_error (hp : 2 ≤ p) (b : Fin s → Fin p) :
    |singularFactor b - 1| ≤ 2 ^ s *
      (((s : ℝ) - (univ.image b).card) * (p : ℝ)⁻¹ + (s : ℝ) ^ 2 * ((p : ℝ)⁻¹) ^ 2) := by
  let u := (p : ℝ)⁻¹
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 1 / 2 := by
    rw [show u = 1 / (p : ℝ) by simp [u]]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  have hden : 0 < (1 - u) ^ s := pow_pos (by linarith) _
  have hdinv : ((1 - u) ^ s)⁻¹ ≤ (2 : ℝ) ^ s := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith))
      ((inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - u)).mpr (by linarith)) _
  have hcard : ((univ.image b).card : ℝ) ≤ s := by
    exact_mod_cast (card_image_le.trans (by simp : (univ : Finset (Fin s)).card ≤ s))
  unfold singularFactor
  simp only [div_eq_mul_inv, one_mul]
  change |(1 - (univ.image b).card * u) * ((1 - u) ^ s)⁻¹ - 1| ≤ _
  rw [show (1 - (univ.image b).card * u) * ((1 - u) ^ s)⁻¹ - 1 =
      ((1 - u) ^ s)⁻¹ * ((((s : ℝ) - (univ.image b).card) * u) -
        ((1 - u) ^ s - (1 - s * u))) by field_simp; ring,
    abs_mul, abs_of_pos (inv_pos.mpr hden)]
  refine mul_le_mul hdinv ?_ (abs_nonneg _) (by positivity)
  refine (abs_sub _ _).trans (add_le_add ?_ (binomial_remainder hu (by linarith) s))
  exact (abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hcard) hu)).le

theorem singularTerm_le (hp : p.Prime) (a : Fin s → ℕ) :
    |singularTerm a p - 1| ≤ singularConstant s * (p : ℝ)⁻¹ := by
  rw [singularTerm, dite_eq_left hp]
  refine (singularFactor_error hp.two_le _).trans ?_
  unfold singularConstant
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hu : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hu' : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
  refine (add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hu)
    (mul_le_mul_of_nonneg_left (sq_le hu hu') (sq_nonneg (s : ℝ)))).trans ?_
  linarith

theorem singularTerm_le_of_not_dvd (hp : p.Prime) (h : ¬p ∣ differenceProduct a) :
    |singularTerm a p - 1| ≤ singularConstant s * ((p : ℝ) ^ 2)⁻¹ := by
  let b : Fin s → Fin p := fun i => ⟨a i % p, Nat.mod_lt _ hp.pos⟩
  have hi : Function.Injective b := by
    intro i j he
    have hm : a i ≡ a j [MOD p] := congrArg Fin.val he
    by_contra hne
    apply h
    rw [prime_dvd_differenceProduct_iff hp]
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨i, j, hij, hm⟩
    · exact ⟨j, i, hji, hm.symm⟩
  rw [singularTerm, dite_eq_left hp]
  refine (singularFactor_error hp.two_le b).trans ?_
  rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin, sub_self, zero_mul, zero_add,
    inv_pow, singularConstant, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α := ℝ) s]) (by positivity)) (by positivity)

private def tailTerm (a : Fin s → ℕ) (y : ℝ) (p : ℕ) : ℝ :=
  if y < (p : ℝ) then singularTerm a p else 1

private theorem tail_sum_le (ha : Function.Injective a) (y : ℝ) (S : Finset ℕ) :
    ∑ p ∈ S, ‖tailTerm a y p - 1‖ ≤ singularConstant s *
      ((∑ p ∈ S.filter (fun p : ℕ => y < (p : ℝ)), ((p : ℝ) ^ 2)⁻¹) + collisionTail a y) := by
  let D := (differenceProduct a).primeFactors.filter (fun p : ℕ => y < (p : ℝ))
  have hc := (singularConstant_pos s).le
  have hb (p : ℕ) : ‖tailTerm a y p - 1‖ ≤ singularConstant s *
      ((if y < (p : ℝ) then ((p : ℝ) ^ 2)⁻¹ else 0) + (if p ∈ D then (p : ℝ)⁻¹ else 0)) := by
    rw [Real.norm_eq_abs, tailTerm]
    by_cases hy : y < (p : ℝ)
    · rw [ite_eq_left hy, ite_eq_left hy]
      by_cases hp : p.Prime
      · by_cases hd : p ∣ differenceProduct a
        · have hm : p ∈ D := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
            ⟨hp, hd, (differenceProduct_pos ha).ne'⟩, hy⟩
          rw [ite_eq_left hm]
          exact (singularTerm_le hp a).trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (by positivity)) hc)
        · exact (singularTerm_le_of_not_dvd hp hd).trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (by split <;> positivity)) hc)
      · rw [singularTerm, dite_eq_right hp, sub_self, abs_zero]
        split <;> positivity
    · rw [ite_eq_right hy, ite_eq_right hy, sub_self, abs_zero]
      split <;> positivity
  refine (sum_le_sum (fun p _ => hb p)).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_filter, ← sum_filter]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonneg (fun p h => (mem_filter.mp h).2) (by intros; positivity))) hc

private theorem tail_hasProd (ha : Function.Injective a) (y : ℝ) :
    HasProd (tailTerm a y) (singularTail a y) := by
  have hs := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  have hnorm : Summable (fun p => ‖tailTerm a y p - 1‖) := by
    apply summable_of_sum_le (fun _ => norm_nonneg _)
      (c := singularConstant s * ((∑' p : ℕ, ((p : ℝ) ^ 2)⁻¹) + collisionTail a y))
    intro S
    exact (tail_sum_le ha y S).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hs.sum_le_tsum _ (by intros; positivity)) le_rfl) (singularConstant_pos s).le)
  have h := multipliable_one_add_of_summable (f := fun p => tailTerm a y p - 1) hnorm
  simp only [add_sub_cancel] at h
  exact h.hasProd

theorem singularTail_hasProd (ha : Function.Injective a) (y : ℝ) :
    HasProd (fun p : ℕ => if y < (p : ℝ) then singularTerm a p else 1) (singularTail a y) :=
  tail_hasProd ha y

theorem singularSeries_hasProd (ha : Function.Injective a) :
    HasProd (singularTerm a) (singularSeries a) := by
  have h : Multipliable (singularTerm a) := by
    have he : tailTerm a (-1) = singularTerm a := by
      funext p
      exact ite_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) p])
    rw [← he]
    exact (tail_hasProd ha _).multipliable
  exact h.hasProd

theorem singularSeries_eq_prod_tail (ha : Function.Injective a) {y : ℝ} (hy : 0 ≤ y) :
    singularSeries a = (∏ p ∈ range (⌊y⌋₊ + 1), singularTerm a p) * singularTail a y := by
  let front (p : ℕ) := if (p : ℝ) ≤ y then singularTerm a p else 1
  have hfront : HasProd front (∏ p ∈ range (⌊y⌋₊ + 1), singularTerm a p) := by
    have hf (p : ℕ) (hp : p ∉ range (⌊y⌋₊ + 1)) : front p = 1 :=
      ite_eq_right fun h => hp (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h)))
    have he : (∏ p ∈ range (⌊y⌋₊ + 1), singularTerm a p) = ∏ p ∈ range (⌊y⌋₊ + 1), front p := by
      refine prod_congr rfl fun p hp => ?_
      exact (ite_eq_left ((Nat.le_floor_iff hy).mp (Nat.le_of_lt_succ (mem_range.mp hp)))).symm
    rw [he]
    exact hasProd_prod_of_ne_finset_one hf
  have he : (fun p => front p * tailTerm a y p) = singularTerm a := by
    funext p
    rcases le_or_gt (p : ℝ) y with h | h
    · simp [front, tailTerm, h, not_lt.mpr h]
    · simp [front, tailTerm, h, h.not_ge]
  have h := hfront.mul (tail_hasProd ha y)
  rw [he] at h
  exact (singularSeries_hasProd ha).unique h

private theorem tail_exp_le (ha : Function.Injective a) (y r : ℝ)
    (hr : ∀ S : Finset ℕ, (∑ p ∈ S.filter (fun p : ℕ => y < (p : ℝ)), ((p : ℝ) ^ 2)⁻¹) ≤ r) :
    |singularTail a y - 1| ≤ exp (singularConstant s * (r + collisionTail a y)) - 1 := by
  have ht := (tail_hasProd ha y).tendsto_prod_nat
  apply le_of_tendsto' (ht.sub_const 1).abs
  intro n
  have h := (range n).norm_prod_one_add_sub_one_le (fun p => tailTerm a y p - 1)
  simp only [add_sub_cancel, Real.norm_eq_abs] at h
  refine h.trans (sub_le_sub (exp_le_exp.mpr ?_) le_rfl)
  simp only [← Real.norm_eq_abs]
  exact (tail_sum_le ha y _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hr _) le_rfl) (singularConstant_pos s).le)

/-- Uniform in all distinct tuples in the given box, with the same cutoff as in S1. -/
theorem eventually_singularTail_lt (s : ℕ) (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ a : Fin s → ℕ, Function.Injective a →
      (∀ i, (a i : ℝ) ≤ H * L) → |singularTail a (log L / 4) - 1| < ε := by
  let r := log (ε + 1) / (4 * singularConstant s)
  have hc := singularConstant_pos s
  have hl : 0 < log (ε + 1) := log_pos (by linarith)
  have hr : 0 < r := div_pos hl (by positivity)
  have hsmall : exp (singularConstant s * (r + r)) - 1 < ε := by
    rw [sub_lt_iff_lt_add, ← lt_log_iff_exp_lt (by positivity)]
    have he : singularConstant s * (r + r) = log (ε + 1) / 2 := by
      unfold r
      field_simp
      ring
    linarith
  have hs := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  obtain ⟨T, hT⟩ := hs.vanishing (gt_mem_nhds hr)
  obtain ⟨N, hN⟩ := T.exists_nat_subset_range
  have hy := tendsto_log_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  filter_upwards [eventually_collisionTail_lt s H hr, hy.eventually (eventually_ge_atTop (N : ℝ))]
    with L hcol hL
  intro a ha hb
  have hrange (S : Finset ℕ) :
      (∑ p ∈ S.filter (fun p : ℕ => log L / 4 < (p : ℝ)), ((p : ℝ) ^ 2)⁻¹) ≤ r := by
    apply le_of_lt
    apply hT
    refine disjoint_left.mpr fun p hp ht => ?_
    have hpN : (p : ℝ) < N := by exact_mod_cast mem_range.mp (hN ht)
    exact (mem_filter.mp hp).2.not_ge (hpN.le.trans hL)
  apply (tail_exp_le ha _ _ hrange).trans_lt
  refine lt_of_le_of_lt ?_ hsmall
  exact sub_le_sub (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (hcol a ha hb).le) (singularConstant_pos s).le)) le_rfl

/-- Relate the finite initial product to the CRT tuple used in `SingularMean`. -/
theorem singularSeries_eq_truncated_mul_tail (ha : Function.Injective a) {y : ℝ} (hy : 0 ≤ y)
    {P : Finset ℕ} (hP : P = (range (⌊y⌋₊ + 1)).filter Nat.Prime)
    (b : CRTTuples P s) (hb : ∀ p : P, ∀ i, (b p i).val = a i % p.val) :
    singularSeries a = truncatedSingular b * singularTail a y := by
  rw [singularSeries_eq_prod_tail ha hy, truncatedSingular]
  congr 1
  have he : (∏ p ∈ range (⌊y⌋₊ + 1), singularTerm a p) = ∏ p ∈ P, singularTerm a p := by
    rw [hP, prod_filter]
    refine prod_congr rfl fun p _ => ?_
    by_cases hp : p.Prime <;> simp [hp, singularTerm]
  rw [he, prod_subtype P (fun p => Iff.rfl)]
  refine prod_congr rfl fun p _ => ?_
  have hp : p.val.Prime := (mem_filter.mp (hP ▸ p.property : p.val ∈
    (range (⌊y⌋₊ + 1)).filter Nat.Prime)).2
  rw [singularTerm, dite_eq_left hp]
  exact congrArg singularFactor (funext fun i => Fin.ext (hb p i).symm)

theorem tendsto_singularTail {α : Type*} {l : Filter α} {scale : α → ℝ} {H : ℝ}
    {shifts : α → Fin s → ℕ} (hscale : Tendsto scale l atTop)
    (hinj : ∀ᶠ x in l, Function.Injective (shifts x))
    (hb : ∀ᶠ x in l, ∀ i, (shifts x i : ℝ) ≤ H * scale x) :
    Tendsto (fun x => singularTail (shifts x) (log (scale x) / 4)) l (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hscale.eventually (eventually_singularTail_lt s H hε), hinj, hb] with x hx hi h
  rw [Real.dist_eq]
  exact hx _ hi h

end PrimeGapChains
