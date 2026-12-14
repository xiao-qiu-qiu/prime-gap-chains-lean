import WeightedCounts
import WindowRegions
import RegionCount

/-! Transfer the analytic normalization by X to the uniform law on the integer starts. -/

open Filter Finset
open scoped BigOperators Topology

namespace PrimeGapChains

private theorem dyadic_card_ratio :
    Tendsto (fun X : ℝ => ((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) / X) atTop (𝓝 1) := by
  have h := (tendsto_nat_floor_mul_div_atTop (by norm_num : (0 : ℝ) ≤ 2)).sub
    tendsto_nat_floor_div_atTop
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with X hX
  rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (show X ≤ 2 * X by linarith)), sub_div]

private theorem dyadic_expect {X : ℝ} (hX : 0 < X) (f : ℕ → ℝ) :
    (𝔼 n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f n) =
      dyadicMean X f / (((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).card : ℝ) / X) := by
  rw [expect_eq_sum_div_card, dyadicMean, div_div_eq_mul_div, mul_right_comm (1 / X),
    one_div, inv_mul_cancel₀ hX.ne', one_mul]

theorem tendsto_expect_of_dyadicMean {f : ℝ → ℕ → ℝ} {u : ℝ}
    (h : Tendsto (fun X => dyadicMean X (f X)) atTop (𝓝 u)) :
    Tendsto (fun X : ℝ => 𝔼 n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f X n) atTop (𝓝 u) := by
  have ht := h.div dyadic_card_ratio one_ne_zero
  rw [div_one] at ht
  exact ht.congr' ((eventually_gt_atTop 0).mono fun X hX => (dyadic_expect hX (f X)).symm)

theorem eventually_expect_le_of_dyadicMean {f : ℝ → ℕ → ℝ} {u v : ℝ} (huv : u < v)
    (h : ∀ᶠ X : ℝ in atTop, dyadicMean X (f X) ≤ u) :
    ∀ᶠ X : ℝ in atTop, (𝔼 n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f X n) ≤ v := by
  have ht := (tendsto_const_nhds (x := u)).div dyadic_card_ratio one_ne_zero
  rw [div_one] at ht
  filter_upwards [eventually_gt_atTop 0, h, ht.eventually (gt_mem_nhds huv)] with X hX hf hv
  rw [dyadic_expect hX]
  exact (div_le_div_of_nonneg_right hf (div_nonneg (Nat.cast_nonneg _) hX.le)).trans hv.le

variable {K : ℕ} {β : Fin K → ℝ} {ε η : ℝ}

/-- For fixed targets and tolerance this is the conclusion of `WeightedCounts`. -/
theorem moment_transfer (V : WindowLayout β ε) (B : ℝ → Option (Fin K) → Finset ℕ)
    (hlist : ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, ∃ w : List (Fin K), V.Listing X n w ∧
      (∀ i, w.count i = regionCount (B X) (some i) n) ∧
      (regionCount (B X) none n = 0 → ∀ q : ℕ, V.Bad X n q → ¬Nat.Prime q))
    (Λ : Fin K → ℝ) (hη : 0 < η) (W : ℝ → ℕ → ℝ)
    (hW : ∀ X n, 0 ≤ W X n)
    (hmass : Tendsto (fun X => dyadicMean X (W X)) atTop (𝓝 1))
    (hsq : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, dyadicMean X (fun n => W X n ^ 2) ≤ C)
    (hfirst : ∀ c : Option (Fin K), ∃ u : ℝ, |u - Option.elim c 0 Λ| < η ∧
      Tendsto (fun X => dyadicMean X (fun n => W X n * regionCount (B X) c n)) atTop (𝓝 u))
    (hsecond : ∀ i : Fin K, ∃ v : ℝ, v < 4 * Λ i ^ 2 + η ∧ ∀ᶠ X : ℝ in atTop,
      dyadicMean X (fun n => W X n * regionCount (B X) (some i) n *
        ((regionCount (B X) (some i) n : ℝ) - 1)) ≤ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let S := Ioc ⌊X⌋₊ ⌊2 * X⌋₊
      ∃ (W' : ℕ → ℝ) (w : ℕ → List (Fin K)) (R₀ : ℕ → ℕ),
        (∀ m ∈ S, V.Listing X m (w m)) ∧
        (∀ m ∈ S, R₀ m = 0 → ∀ q : ℕ, V.Bad X m q → ¬ Nat.Prime q) ∧
        MomentBounds S W' (fun i m => (w m).count i) R₀ Λ 4 η C := by
  obtain ⟨C, hC, hs⟩ := hsq
  have hmass' := (tendsto_expect_of_dyadicMean hmass).eventually
    (gt_mem_nhds (show (1 : ℝ) < 1 + η by linarith))
  have hs' := eventually_expect_le_of_dyadicMean (f := fun X n => W X n ^ 2)
    (show C < C + 1 by linarith) hs
  have hfirst' (c : Option (Fin K)) : ∀ᶠ X : ℝ in atTop,
      |(𝔼 n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, W X n * regionCount (B X) c n) - Option.elim c 0 Λ| ≤ η := by
    obtain ⟨u, hu, hlim⟩ := hfirst c
    have ht := tendsto_expect_of_dyadicMean
      (f := fun X n => W X n * regionCount (B X) c n) hlim
    exact (((ht.sub_const (Option.elim c 0 Λ)).abs).eventually (gt_mem_nhds hu)).mono
      fun _ hx => hx.le
  have hsecond' (i : Fin K) : ∀ᶠ X : ℝ in atTop,
      (𝔼 n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, W X n * regionCount (B X) (some i) n *
        ((regionCount (B X) (some i) n : ℝ) - 1)) ≤ 4 * Λ i ^ 2 + η := by
    obtain ⟨v, hv, hv'⟩ := hsecond i
    exact eventually_expect_le_of_dyadicMean (f := fun X n =>
      W X n * regionCount (B X) (some i) n * ((regionCount (B X) (some i) n : ℝ) - 1)) hv hv'
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [hlist, hmass', hs', eventually_all.mpr hfirst', eventually_all.mpr hsecond']
    with X hl hm hw hf hfac
  choose w hlisting hcount hbad using hl
  refine ⟨W X, w, regionCount (B X) none, fun n _ => hlisting n, fun n _ => hbad n, ?_⟩
  have he : (fun i n => (w n).count i) = (fun i n => regionCount (B X) (some i) n) :=
    funext fun i => funext fun n => hcount n i
  rw [he]
  refine ⟨fun n _ => hW X n, hm.le, hw, ?_, fun i => hf (some i), hfac⟩
  simpa using (abs_le.mp (hf none)).2

end PrimeGapChains
