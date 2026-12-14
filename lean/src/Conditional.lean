import WeightedCounts

open Filter Finset Real
open scoped Classical
namespace PrimeGapChains

theorem conditional_boxes {k K : ℕ}
    (hw : ∀ (β : Fin K → ℝ), Monotone β → ∀ ε : ℝ, 0 < ε →
      ∀ V : WindowLayout β ε, WeightedCounts V)
    (ht : (k = 1 ∧ 5 ≤ K) ∨
      (2 ≤ k ∧ 8 * (k : ℝ)^2 - 2 * k * (harmonic (k-1) : ℝ) - 2 < K))
    (β : Fin K → ℝ) (hβ : Monotone β) (ε : ℝ) (hε : 0 < ε) :
    let p := fun n => (Nat.nth Nat.Prime n : ℝ)
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∃ s : Finset ℕ,
      c * X / log X ≤ s.card ∧ ∀ n ∈ s, (X < p n ∧ p (n+k) ≤ 2 * X) ∧
        ∃ f : Fin (k+1) → Fin K, StrictMono f ∧ ∀ j : ℕ, ∀ hj : j < k,
          |(p (n+j+1) - p (n+j)) / log (p (n+j)) -
            (β (f ⟨j+1, by omega⟩) - β (f ⟨j, by omega⟩))| < ε :=
  differenceBoxes_of_weightedCounts ht hw β hβ ε hε

theorem conditional_chains {k : ℕ} (hk : 1 ≤ k) {C A : ℝ} (hC : 0 < C) (hA : 1 < A)
    (hw : ∀ (K : ℕ) (β : Fin K → ℝ), Monotone β → ∀ ε : ℝ, 0 < ε →
      ∀ V : WindowLayout β ε, WeightedCounts V) :
    let p := fun n => (Nat.nth Nat.Prime n : ℝ)
    let d := fun n => p (n+1) - p n
    ∃ D : ℝ, C < D ∧ ∀ rising : Bool,
      let good := fun n : ℕ =>
        (∀ j : ℕ, j < k → C < d (n+j) / log (p (n+j)) ∧ d (n+j) / log (p (n+j)) < D) ∧
        ∀ j : ℕ, j+1 < k → if rising then A * d (n+j) < d (n+j+1)
          else A * d (n+j+1) < d (n+j)
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∃ s : Finset ℕ,
        c * X / log X ≤ s.card ∧ ∀ n ∈ s, (X < p n ∧ p (n+k) ≤ 2 * X) ∧ good n) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, δ * N ≤ (((range N).filter good).card : ℝ) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (8 * (k : ℝ)^2 - 2 * k * (harmonic (k-1) : ℝ) - 2)
  have ht : BasicThreshold k (K+5) := by
    by_cases h : k = 1
    · exact Or.inl ⟨h,by omega⟩
    · exact Or.inr ⟨by omega,hK.trans_le (by exact_mod_cast Nat.le_add_right K 5)⟩
  obtain ⟨hd,hr,hf⟩ := chains_of_differenceBoxes
    (differenceBoxes_of_weightedCounts ht (hw _)) hC hA
  refine ⟨_,hd,?_⟩
  intro rising
  cases rising
  · exact ⟨hf,index_density hk _ hf⟩
  · exact ⟨hr,index_density hk _ hr⟩

end PrimeGapChains
