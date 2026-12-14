import PrimeGapChains
import ShiftComplete
import ShiftSample
import ChenPair
import SharpTransfer

/-! The sharpened fixed-precision difference boxes. Prime indices start at zero. -/

open Filter Finset Real
open scoped Classical
namespace PrimeGapChains

theorem sharp_pair_bound : SharpPairBound :=
  sharpPair_of_chen (chen_input_of_distribution (pairDistribution_of_shift sift_shift_estimate))

theorem difference_boxes_sharp {k K : ℕ}
    (ht : (k = 1 ∧ 4 ≤ K) ∨
      (2 ≤ k ∧ 7.998 * (k : ℝ)^2 - 2 * k * (harmonic (k-1) : ℝ) - 2 < K))
    (β : Fin K → ℝ) (hβ : Monotone β) (ε : ℝ) (hε : 0 < ε) :
    let p := fun n => (Nat.nth Nat.Prime n : ℝ)
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∃ s : Finset ℕ,
      c * X / log X ≤ s.card ∧ ∀ n ∈ s, (X < p n ∧ p (n+k) ≤ 2 * X) ∧
        ∃ f : Fin (k+1) → Fin K, StrictMono f ∧ ∀ j : ℕ, ∀ hj : j < k,
          |(p (n+j+1) - p (n+j)) / log (p (n+j)) -
            (β (f ⟨j+1, by omega⟩) - β (f ⟨j, by omega⟩))| < ε :=
  sharp_difference_boxes_of_weightedCounts
    (fun _ _ _ _ => sharp_weighted_counts_of_pair sharp_pair_bound) ht β hβ ε hε

theorem difference_boxes_sharp_index_density {k K : ℕ}
    (ht : (k = 1 ∧ 4 ≤ K) ∨
      (2 ≤ k ∧ 7.998 * (k : ℝ)^2 - 2 * k * (harmonic (k-1) : ℝ) - 2 < K))
    (β : Fin K → ℝ) (hβ : Monotone β) (ε : ℝ) (hε : 0 < ε) :
    let p := fun n => (Nat.nth Nat.Prime n : ℝ)
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      δ * N ≤ (#{n ∈ range N | ∃ f : Fin (k+1) → Fin K, StrictMono f ∧
        ∀ j : ℕ, ∀ hj : j < k, |(p (n+j+1) - p (n+j)) / log (p (n+j)) -
          (β (f ⟨j+1, by omega⟩) - β (f ⟨j, by omega⟩))| < ε} : ℝ) :=
  sharp_index_density_of_weightedCounts
    (fun _ _ _ _ => sharp_weighted_counts_of_pair sharp_pair_bound) ht β hβ ε hε

theorem four_nodes (β : Fin 4 → ℝ) (hβ : Monotone β) (ε : ℝ) (hε : 0 < ε) :
    let p := fun n => (Nat.nth Nat.Prime n : ℝ)
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∃ s : Finset ℕ,
      c * X / log X ≤ s.card ∧ ∀ n ∈ s, (X < p n ∧ p (n+1) ≤ 2 * X) ∧
        ∃ i j : Fin 4, i < j ∧
          |(p (n+1) - p n) / log (p n) - (β j - β i)| < ε := by
  obtain ⟨c,hc,he⟩ := difference_boxes_sharp (k := 1) (.inl ⟨rfl,le_rfl⟩) β hβ ε hε
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with X hx
  obtain ⟨s,hs,hm⟩ := hx
  refine ⟨s,hs,fun n hn => ?_⟩
  obtain ⟨hr,f,hf,hd⟩ := hm n hn
  exact ⟨hr,f 0,f 1,hf (by decide : (0 : Fin 2) < 1),hd 0 (by decide)⟩

theorem twenty_six_nodes (β : Fin 26 → ℝ) (hβ : Monotone β) (ε : ℝ) (hε : 0 < ε) :
    let p := fun n => (Nat.nth Nat.Prime n : ℝ)
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∃ s : Finset ℕ,
      c * X / log X ≤ s.card ∧ ∀ n ∈ s, (X < p n ∧ p (n+2) ≤ 2 * X) ∧
        ∃ i j l : Fin 26, i < j ∧ j < l ∧
          |(p (n+1) - p n) / log (p n) - (β j - β i)| < ε ∧
          |(p (n+2) - p (n+1)) / log (p (n+1)) - (β l - β j)| < ε := by
  obtain ⟨c,hc,he⟩ := difference_boxes_sharp (k := 2) (SharpThreshold.two le_rfl) β hβ ε hε
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with X hx
  obtain ⟨s,hs,hm⟩ := hx
  refine ⟨s,hs,fun n hn => ?_⟩
  obtain ⟨hr,f,hf,hd⟩ := hm n hn
  exact ⟨hr,f 0,f 1,f 2,hf (by decide : (0 : Fin 3) < 1),hf (by decide : (1 : Fin 3) < 2),
    hd 0 (by decide),hd 1 (by decide)⟩

end PrimeGapChains
