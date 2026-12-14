import JoinedProof

/- Independent types for the eight exported theorems. -/
open scoped Classical

/- Exact arithmetic in the paper's Chen coefficient. -/
example :
    let c : ℚ := 2 / 0.499999 * (1 + 0.1 ^ 2 / 4 - 3 * 0.1 ^ 3 / 20)
      - 0.1 ^ 2 * 0.9 / (4 * 0.16129) + 46 * 0.096 ^ 3 / 12
    c = 3905118634001 / 976560546875 ∧ c < 3.998850 := by
  norm_num

section
variable {k K : ℕ}
local notation "p" => (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ))
local notation "d" => (fun n : ℕ => p (n + 1) - p n)
local notation "g" => (fun n : ℕ => d n / Real.log (p n))

variable (basic : (k = 1 ∧ 5 ≤ K) ∨
  (2 ≤ k ∧ 8 * (k : ℝ) ^ 2 - 2 * k * (harmonic (k - 1) : ℝ) - 2 < K))
  (sharp : (k = 1 ∧ 4 ≤ K) ∨
  (2 ≤ k ∧ 7.998 * (k : ℝ) ^ 2 - 2 * k * (harmonic (k - 1) : ℝ) - 2 < K))
  (β : Fin K → ℝ) (ordered : Monotone β) (ε : ℝ) (pos : 0 < ε)

private abbrev matchesBox (k : ℕ) (β : Fin K → ℝ) (ε : ℝ) (n : ℕ) :=
  ∃ f : Fin (k+1) → Fin K, StrictMono f ∧
  ∀ j : ℕ, ∀ hj : j < k,
    |g (n+j) - (β (f ⟨j+1, Nat.succ_lt_succ hj⟩) - β (f ⟨j, Nat.lt_succ_of_lt hj⟩))| < ε

include basic ordered pos in
example : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop, ∃ s : Finset ℕ,
    c * X / Real.log X ≤ s.card ∧ ∀ n ∈ s, (X < p n ∧ p (n+k) ≤ 2*X) ∧ matchesBox k β ε n :=
  PrimeGapChains.difference_boxes basic β ordered ε pos

include sharp ordered pos in
example : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop, ∃ s : Finset ℕ,
    c * X / Real.log X ≤ s.card ∧ ∀ n ∈ s, (X < p n ∧ p (n+k) ≤ 2*X) ∧ matchesBox k β ε n :=
  PrimeGapChains.difference_boxes_sharp sharp β ordered ε pos

include basic ordered pos in
example : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in Filter.atTop,
    δ * N ≤ ((Finset.range N).filter (matchesBox k β ε)).card :=
  PrimeGapChains.difference_boxes_index_density basic β ordered ε pos

include sharp ordered pos in
example : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in Filter.atTop,
    δ * N ≤ ((Finset.range N).filter (matchesBox k β ε)).card :=
  PrimeGapChains.difference_boxes_sharp_index_density sharp β ordered ε pos

include pos in
example (x : Fin 4 → ℝ) (hx : Monotone x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop, ∃ s : Finset ℕ,
      c * X / Real.log X ≤ s.card ∧ ∀ n ∈ s, (X < p n ∧ p (n+1) ≤ 2*X) ∧
        ∃ i j : Fin 4, i < j ∧ |g n - (x j - x i)| < ε :=
  PrimeGapChains.four_nodes x hx ε pos

include pos in
example (x : Fin 26 → ℝ) (hx : Monotone x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop, ∃ s : Finset ℕ,
      c * X / Real.log X ≤ s.card ∧ ∀ n ∈ s, (X < p n ∧ p (n+2) ≤ 2*X) ∧
        ∃ i j l : Fin 26, i < j ∧ j < l ∧
          |g n - (x j - x i)| < ε ∧ |g (n+1) - (x l - x j)| < ε :=
  PrimeGapChains.twenty_six_nodes x hx ε pos

variable (hk : 1 ≤ k) {C A : ℝ} (hC : 0 < C) (hA : 1 < A)

include hk hC hA in
example : ∃ D c : ℝ, D = 4 * (C+1) * (4 * (A+1)) ^ (8*k^2) + 2 ∧ C < D ∧ 0 < c ∧
    ∀ᶠ X : ℝ in Filter.atTop, ∀ rising : Bool, ∃ s : Finset ℕ,
      c * X / Real.log X ≤ s.card ∧ ∀ n ∈ s,
        (X < p n ∧ p (n+k) ≤ 2*X) ∧
        (∀ j : ℕ, j < k → C < g (n+j) ∧ g (n+j) < D) ∧
        ∀ j : ℕ, j+1 < k →
          if rising then A * d (n+j) < d (n+j+1) else A * d (n+j+1) < d (n+j) :=
  PrimeGapChains.prime_gap_chains hk hC hA

include hk hC hA in
example : ∃ D : ℝ, C < D ∧ ∀ rising : Bool, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in Filter.atTop,
    δ * N ≤ ((Finset.range N).filter (fun n =>
      (∀ j : ℕ, j < k → C < g (n+j) ∧ g (n+j) < D) ∧
      ∀ j : ℕ, j+1 < k →
        if rising then A * d (n+j) < d (n+j+1) else A * d (n+j+1) < d (n+j))).card :=
  PrimeGapChains.prime_gap_chains_index_density hk hC hA
end
