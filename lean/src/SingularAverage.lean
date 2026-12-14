import Period
import RepeatLoss
import SingularTail

/-! The singular series averaged over distinct tuples of shifts in unions of intervals. -/

open Finset Filter Real
open scoped Classical Topology
noncomputable section

namespace PrimeGapChains

variable {s m : ℕ} {α : Type*} {l : Filter α} {scale : α → ℝ} {c H : ℝ}
    {S : α → Fin s → Finset ℕ}

/-- No disjointness between intervals or between the coordinate sets is required. -/
def IntervalUnions (m : ℕ) (T : Fin s → Finset ℕ) : Prop :=
  ∃ (J : Fin s → Finset ℕ) (a b : Fin s → ℕ → ℕ),
    (∀ i, T i = (J i).biUnion fun j => Ico (a i j) (b i j)) ∧ ∀ i, (J i).card ≤ m

private def initialSeries (L : ℝ) (a : Fin s → ℕ) : ℝ :=
  shiftSingular (Nat.primesLE ⌊log L / 4⌋₊) (fun _ hp => Nat.prime_of_mem_primesLE hp) a

private theorem initial_mean (hc : 0 < c) (hscale : Tendsto scale l atTop)
    (hS : ∀ᶠ x in l, ∀ i, scale x * c ≤ ((S x i).card : ℝ))
    (hI : ∀ᶠ x in l, IntervalUnions m (S x)) :
    Tendsto (fun x => (∑ a ∈ Fintype.piFinset (S x), initialSeries (scale x) a) /
      (∏ i, ((S x i).card : ℝ))) l (𝓝 1) := by
  let δ (x : α) := (primorial ⌊log (scale x) / 4⌋₊ : ℝ) / scale x * (m / c : ℝ)
  have hδ : Tendsto δ l (𝓝 0) := by
    simpa only [δ, Function.comp_def, zero_mul] using
      (period_ratio.comp hscale).mul_const (m / c : ℝ)
  have hlo : Tendsto (fun x => max 0 (1 - δ x) ^ s) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (0 : ℝ)) |>.max (hδ.const_sub 1)).pow s
  have hhi : Tendsto (fun x => (1 + δ x) ^ s) l (𝓝 1) := by
    simpa using (hδ.const_add 1).pow s
  have bounds : ∀ᶠ x in l,
      let M := (∑ a ∈ Fintype.piFinset (S x), initialSeries (scale x) a) / (∏ i, ((S x i).card : ℝ))
      max 0 (1 - δ x) ^ s ≤ M ∧ M ≤ (1 + δ x) ^ s := by
    filter_upwards [hscale.eventually (eventually_gt_atTop 0), hS, hI] with x hx hs hi
    obtain ⟨J, a, b, he, hm⟩ := hi
    have hn (i) : (S x i).Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hx hc).trans_le (hs i)))
    refine interval_mean_bounds (Nat.primesLE ⌊log (scale x) / 4⌋₊)
      (fun _ hp => Nat.prime_of_mem_primesLE hp) (S x) hn J a b he ?_
    intro i
    have hp (n : ℕ) : period (Nat.primesLE n) = primorial n := by
      unfold period
      exact prod_attach (Nat.primesLE n) id
    rw [hp]
    calc
      _ ≤ (primorial ⌊log (scale x) / 4⌋₊ : ℝ) * m :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm i)) (Nat.cast_nonneg _)
      _ = δ x * (scale x * c) := by unfold δ; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs i) (by unfold δ; positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

private def distinctMean (T : Fin s → Finset ℕ) (F : (Fin s → ℕ) → ℝ) : ℝ :=
  (∑ a ∈ Fintype.piFinset T with Function.Injective a, F a) / (∏ i, ((T i).card : ℝ))

private theorem distinct_initial_mean (hc : 0 < c) (hscale : Tendsto scale l atTop)
    (hS : ∀ᶠ x in l, ∀ i, scale x * c ≤ ((S x i).card : ℝ))
    (hI : ∀ᶠ x in l, IntervalUnions m (S x)) :
    Tendsto (fun x => distinctMean (S x) (initialSeries (scale x))) l (𝓝 1) := by
  have h := (initial_mean hc hscale hS hI).sub (tendsto_repeatLoss hc hscale hS)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with x
  have hsum := sum_filter_add_sum_filter_not (Fintype.piFinset (S x))
    Function.Injective (initialSeries (scale x))
  unfold distinctMean repeatLoss initialSeries at *
  rw [← sub_div, ← hsum, add_sub_cancel_right]

private theorem tail_mean_error {T : Fin s → Finset ℕ} {L ε : ℝ} (hL : 1 ≤ L)
    (ht : ∀ a : Fin s → ℕ, Function.Injective a → (∀ i, (a i : ℝ) ≤ H * L) →
      |singularTail a (log L / 4) - 1| < ε)
    (hb : ∀ i, ∀ a ∈ T i, (a : ℝ) ≤ H * L) :
    |distinctMean T singularSeries - distinctMean T (initialSeries L)| ≤
      ε * distinctMean T (initialSeries L) := by
  have hvol : 0 ≤ ∏ i, ((T i).card : ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
  unfold distinctMean
  rw [← sub_div, abs_div, abs_of_nonneg hvol, ← mul_div_assoc, ← sum_sub_distrib, mul_sum]
  apply div_le_div_of_nonneg_right _ hvol
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro a ha
  obtain ⟨hmem, hinj⟩ := mem_filter.mp ha
  have htail := ht a hinj (fun i => hb i _ (Fintype.mem_piFinset.mp hmem i))
  let P := Nat.primesLE ⌊log L / 4⌋₊
  have hP : ∀ p ∈ P, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primesLE hp
  have hpos : 0 ≤ initialSeries L a := truncatedSingular_nonneg hP _
  have he : singularSeries a = initialSeries L a * singularTail a (log L / 4) := by
    refine singularSeries_eq_truncated_mul_tail hinj (div_nonneg (log_nonneg hL) (by norm_num))
      (Nat.primesLE_eq_filter_range _) (tupleEquiv P hP s (fun i => (a i : ZMod (period P)))) ?_
    exact fun p i => residueEquiv_natCast P hP (a i) p
  rw [he, ← mul_sub_one, abs_mul, abs_of_nonneg hpos, mul_comm ε]
  exact mul_le_mul_of_nonneg_left htail.le hpos

/-- The full singular series has mean one on distinct tuples, with normalization by
the volume of the original box. The sets and their decompositions may vary with the scale. -/
theorem tendsto_singular_average (hc : 0 < c) (hscale : Tendsto scale l atTop)
    (hS : ∀ᶠ x in l, ∀ i, scale x * c ≤ ((S x i).card : ℝ))
    (hI : ∀ᶠ x in l, IntervalUnions m (S x))
    (hb : ∀ᶠ x in l, ∀ i, ∀ a ∈ S x i, (a : ℝ) ≤ H * scale x) :
    Tendsto (fun x => (∑ a ∈ Fintype.piFinset (S x) with Function.Injective a, singularSeries a) /
      (∏ i, ((S x i).card : ℝ))) l (𝓝 1) := by
  have h := distinct_initial_mean hc hscale hS hI
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hscale.eventually (eventually_ge_atTop 1), hb,
    hscale.eventually (eventually_singularTail_lt s H (show 0 < ε / 4 by positivity)),
    h.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    (Metric.tendsto_nhds.mp h) (ε / 2) (by positivity)] with x hx hbx ht htwo hhalf
  change dist (distinctMean (S x) singularSeries) 1 < ε
  refine (dist_triangle _ (distinctMean (S x) (initialSeries (scale x))) _).trans_lt ?_
  rw [Real.dist_eq]
  have herr := tail_mean_error hx ht hbx
  have hsmall := mul_le_mul_of_nonneg_left htwo.le (show 0 ≤ ε / 4 by positivity)
  linarith

end PrimeGapChains

end
