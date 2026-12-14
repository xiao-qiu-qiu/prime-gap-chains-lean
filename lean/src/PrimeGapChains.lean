import Conditional
import TunedMoments

/-! Unconditional fixed-precision prime-gap theorems. Indices start at zero. -/

open Filter Finset Real
open scoped Classical
namespace PrimeGapChains

theorem difference_boxes {k K : ℕ}
    (ht : (k = 1 ∧ 5 ≤ K) ∨
      (2 ≤ k ∧ 8 * (k : ℝ)^2 - 2 * k * (harmonic (k-1) : ℝ) - 2 < K))
    (β : Fin K → ℝ) (hβ : Monotone β) (ε : ℝ) (hε : 0 < ε) :
    let p := fun n => (Nat.nth Nat.Prime n : ℝ)
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∃ s : Finset ℕ,
      c * X / log X ≤ s.card ∧ ∀ n ∈ s, (X < p n ∧ p (n+k) ≤ 2 * X) ∧
        ∃ f : Fin (k+1) → Fin K, StrictMono f ∧ ∀ j : ℕ, ∀ hj : j < k,
          |(p (n+j+1) - p (n+j)) / log (p (n+j)) -
            (β (f ⟨j+1, by omega⟩) - β (f ⟨j, by omega⟩))| < ε :=
  conditional_boxes (fun _ _ _ _ => weighted_counts) ht β hβ ε hε

theorem difference_boxes_index_density {k K : ℕ}
    (ht : (k = 1 ∧ 5 ≤ K) ∨
      (2 ≤ k ∧ 8 * (k : ℝ)^2 - 2 * k * (harmonic (k-1) : ℝ) - 2 < K))
    (β : Fin K → ℝ) (hβ : Monotone β) (ε : ℝ) (hε : 0 < ε) :
    let p := fun n => (Nat.nth Nat.Prime n : ℝ)
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      δ * N ≤ (#{n ∈ range N | ∃ f : Fin (k+1) → Fin K, StrictMono f ∧
        ∀ j : ℕ, ∀ hj : j < k, |(p (n+j+1) - p (n+j)) / log (p (n+j)) -
          (β (f ⟨j+1, by omega⟩) - β (f ⟨j, by omega⟩))| < ε} : ℝ) := by
  have hk : 0 < k := by rcases ht with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  apply index_density hk
  exact difference_boxes ht β hβ ε hε

theorem prime_gap_chains {k : ℕ} (hk : 1 ≤ k) {C A : ℝ} (hC : 0 < C) (hA : 1 < A) :
    let p := fun n => (Nat.nth Nat.Prime n : ℝ)
    let d := fun n => p (n+1) - p n
    ∃ D c : ℝ, D = 4 * (C+1) * (4 * (A+1)) ^ (8*k^2) + 2 ∧ C < D ∧ 0 < c ∧
      ∀ᶠ X : ℝ in atTop, ∀ rising : Bool, ∃ s : Finset ℕ,
        c * X / log X ≤ s.card ∧ ∀ n ∈ s,
          (X < p n ∧ p (n+k) ≤ 2 * X) ∧
          (∀ j : ℕ, j < k → C < d (n+j) / log (p (n+j)) ∧ d (n+j) / log (p (n+j)) < D) ∧
          ∀ j : ℕ, j+1 < k → if rising then A * d (n+j) < d (n+j+1)
            else A * d (n+j+1) < d (n+j) := by
  have ht : BasicThreshold k (8*k^2+1) := by
    by_cases h : k = 1
    · subst k
      exact Or.inl ⟨rfl,by norm_num⟩
    refine Or.inr ⟨by omega,?_⟩
    have hh : 0 ≤ (harmonic (k-1) : ℝ) := by
      rw [harmonic,Rat.cast_sum]
      exact sum_nonneg fun i _ => by rw [Rat.cast_inv,Rat.cast_natCast]; positivity
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh]
  obtain ⟨hd,⟨c₁,hc₁,hr⟩,⟨c₂,hc₂,hf⟩⟩ := chains_of_differenceBoxes
    (differenceBoxes_of_weightedCounts ht (fun _ _ _ _ => weighted_counts)) hC hA
  refine ⟨_,min c₁ c₂, rfl,hd,lt_min hc₁ hc₂,?_⟩
  filter_upwards [hr,hf,eventually_gt_atTop 1] with X hu hv hx
  have hm {c : ℝ} (hc : min c₁ c₂ ≤ c) :
      min c₁ c₂ * X / log X ≤ c * X / log X :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (zero_lt_one.trans hx).le)
      (log_pos hx).le
  intro rising
  cases rising with
  | false =>
    obtain ⟨s,hs,h⟩ := hv
    exact ⟨s,(hm (min_le_right _ _)).trans hs,h⟩
  | true =>
    obtain ⟨s,hs,h⟩ := hu
    exact ⟨s,(hm (min_le_left _ _)).trans hs,h⟩

theorem prime_gap_chains_index_density {k : ℕ} (hk : 1 ≤ k) {C A : ℝ}
    (hC : 0 < C) (hA : 1 < A) :
    let p := fun n => (Nat.nth Nat.Prime n : ℝ)
    let d := fun n => p (n+1) - p n
    ∃ D : ℝ, C < D ∧ ∀ rising : Bool, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      δ * N ≤ (#{n ∈ range N |
        (∀ j : ℕ, j < k → C < d (n+j) / log (p (n+j)) ∧ d (n+j) / log (p (n+j)) < D) ∧
        ∀ j : ℕ, j+1 < k → if rising then A * d (n+j) < d (n+j+1)
          else A * d (n+j+1) < d (n+j)} : ℝ) := by
  obtain ⟨D,c,_,hD,hc,h⟩ := prime_gap_chains hk hC hA
  refine ⟨D,hD,fun rising => ?_⟩
  apply index_density hk
  exact ⟨c,hc,h.mono fun _ hX => hX rising⟩

end PrimeGapChains
