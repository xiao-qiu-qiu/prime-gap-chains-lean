import SingularAverage

/-! Summing a uniform mixed-moment estimate over one fixed equality pattern. -/

open Finset Filter
open scoped Classical Topology

namespace PrimeGapChains

variable {s m : ℕ} {α : Type*} {l : Filter α} {L : α → ℝ} {H C : ℝ}
  {S : α → Fin s → Finset ℕ} {ξ : Fin s → ℝ} {F : α → (Fin s → ℕ) → ℝ}

private theorem eventually_size_lower (hL : Tendsto L l atTop) (hξ : ∀ i, 0 < ξ i)
    (hsize : ∀ i, Tendsto (fun x => ((S x i).card : ℝ) / L x) l (𝓝 (ξ i))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in l, ∀ i, L x * c ≤ ((S x i).card : ℝ) := by
  obtain ⟨c, hc, hmin⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i, c < ξ i := by
    rcases (univ : Finset (Fin s)).eq_empty_or_nonempty with he | hn
    · exact ⟨1, zero_lt_one, fun i => (notMem_empty i (he ▸ mem_univ i)).elim⟩
    obtain ⟨j, _, hj⟩ := univ.exists_min_image ξ hn
    exact ⟨ξ j / 2, half_pos (hξ j), fun i => (half_lt_self (hξ j)).trans_le (hj i (mem_univ _))⟩
  refine ⟨c, hc, eventually_all.mpr ?_⟩
  intro i
  filter_upwards [hL.eventually (eventually_gt_atTop 0),
    (hsize i).eventually (lt_mem_nhds (hmin i))] with x hx hi
  rw [mul_comm]
  exact (le_div_iff₀ hx).mp hi.le

private theorem normalized_pattern_error (hL : Tendsto L l atTop)
    (hξ : ∀ i, 0 < ξ i)
    (hsize : ∀ i, Tendsto (fun x => ((S x i).card : ℝ) / L x) l (𝓝 (ξ i)))
    (herr : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, ∀ a ∈ Fintype.piFinset (S x),
      Function.Injective a → |L x ^ s * F x a - singularSeries a * C| ≤ ε) :
    Tendsto (fun x =>
      (∑ a ∈ Fintype.piFinset (S x) with Function.Injective a,
        (L x ^ s * F x a - singularSeries a * C)) / (∏ i, ((S x i).card : ℝ))) l (𝓝 0) := by
  obtain ⟨c, hc, hs⟩ := eventually_size_lower hL hξ hsize
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hL.eventually (eventually_gt_atTop 0), hs, herr _ (half_pos hε)]
    with x hx hcard he
  have hv : 0 < ∏ i, ((S x i).card : ℝ) :=
    prod_pos fun i _ => (mul_pos hx hc).trans_le (hcard i)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hv]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [div_le_iff₀ hv]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun a ha =>
    he a (mem_filter.mp ha).1 (mem_filter.mp ha).2)).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_comm (ε / 2)]
  apply mul_le_mul_of_nonneg_right _ (half_pos hε).le
  rw [← Nat.cast_prod, ← Fintype.card_piFinset]
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

/-- Summation over the free distinct shifts in a pattern. Dimension zero is included. -/
theorem tendsto_pattern_average (hL : Tendsto L l atTop) (hξ : ∀ i, 0 < ξ i)
    (hsize : ∀ i, Tendsto (fun x => ((S x i).card : ℝ) / L x) l (𝓝 (ξ i)))
    (hI : ∀ᶠ x in l, IntervalUnions m (S x))
    (hb : ∀ᶠ x in l, ∀ i, ∀ a ∈ S x i, (a : ℝ) ≤ H * L x)
    (herr : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, ∀ a ∈ Fintype.piFinset (S x),
      Function.Injective a → |L x ^ s * F x a - singularSeries a * C| ≤ ε) :
    Tendsto (fun x => ∑ a ∈ Fintype.piFinset (S x) with Function.Injective a, F x a)
      l (𝓝 (C * ∏ i, ξ i)) := by
  obtain ⟨c, hc, hs⟩ := eventually_size_lower hL hξ hsize
  have hmean := tendsto_singular_average hc hL hs hI hb
  have herror := normalized_pattern_error hL hξ hsize herr
  have hvol := tendsto_finsetProd univ (fun i _ => hsize i)
  have h := ((hmean.mul_const C).add herror).mul hvol
  rw [one_mul, add_zero] at h
  apply h.congr'
  filter_upwards [hL.eventually (eventually_gt_atTop 0), hs] with x hx hcard
  have hv : 0 < ∏ i, ((S x i).card : ℝ) :=
    prod_pos fun i _ => (mul_pos hx hc).trans_le (hcard i)
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fin]
  rw [div_mul_eq_mul_div, ← add_div, add_sub_cancel, div_mul_div_comm]
  field_simp

/-- Several free shifts may use the same color, hence exactly the same interval union. -/
theorem tendsto_colored_pattern_average {κ : Type*} [Fintype κ]
    {B : α → κ → Finset ℕ} {η : κ → ℝ} (color : Fin s → κ)
    (hL : Tendsto L l atTop) (hη : ∀ j, 0 < η j)
    (hsize : ∀ j, Tendsto (fun x => ((B x j).card : ℝ) / L x) l (𝓝 (η j)))
    (hI : ∀ j, ∀ᶠ x in l, ∃ (J : Finset ℕ) (a b : ℕ → ℕ),
      B x j = J.biUnion (fun k => Ico (a k) (b k)) ∧ J.card ≤ m)
    (hb : ∀ j, ∀ᶠ x in l, ∀ a ∈ B x j, (a : ℝ) ≤ H * L x)
    (herr : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, ∀ a ∈ Fintype.piFinset (fun i => B x (color i)),
      Function.Injective a → |L x ^ s * F x a - singularSeries a * C| ≤ ε) :
    Tendsto (fun x => ∑ a ∈ Fintype.piFinset (fun i => B x (color i)) with Function.Injective a,
      F x a) l (𝓝 (C * ∏ i, η (color i))) := by
  refine tendsto_pattern_average (S := fun x i => B x (color i)) (m := m) (H := H) hL
    (fun i => hη (color i)) (fun i => hsize (color i)) ?_ ?_ herr
  · filter_upwards [eventually_all.mpr hI] with x hx
    choose J a b he hm using hx
    exact ⟨fun i => J (color i), fun i => a (color i), fun i => b (color i),
      fun i => he (color i), fun i => hm (color i)⟩
  · filter_upwards [eventually_all.mpr hb] with x hx
    exact fun i => hx (color i)

end PrimeGapChains
