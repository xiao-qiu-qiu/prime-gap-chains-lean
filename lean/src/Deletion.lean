import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic

open Finset
namespace PrimeGapChains

theorem supported_prime_divisor {p d : ℕ} (hp : p.Prime) (hd : d ∣ p) (hs : d < p) :
    d = 1 := (hp.eq_one_or_self_of_dvd d hd).resolve_right hs.ne

/-- Once the marked coordinates are set to zero, their contribution depends
only on how many were selected. The unmarked set is kept fixed. -/
theorem deletion_sum {α : Type*} [DecidableEq α] (B A : Finset α) (hA : A ⊆ B)
    (F : Finset α → ℝ) (G : Finset α → ℕ → ℝ)
    (h : ∀ U ⊆ B \ A, ∀ V ⊆ A, F (U ∪ V) = G U V.card) :
    ∑ T ∈ B.powerset, F T = ∑ U ∈ (B \ A).powerset,
      ∑ l ∈ range (A.card + 1), (A.card.choose l : ℝ) * G U l := by
  have split : ∑ T ∈ B.powerset, F T =
      ∑ U ∈ (B \ A).powerset, ∑ V ∈ A.powerset, F (U ∪ V) := by
    rw [← sum_product']
    refine sum_bij' (fun T _ => (T \ A, T ∩ A)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      exact mem_product.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hT)
        (Subset.refl _)), mem_powerset.mpr inter_subset_right⟩
    · rintro ⟨U,V⟩ hp
      simp only [mem_product, mem_powerset] at hp
      exact mem_powerset.mpr (union_subset (hp.1.trans sdiff_subset) (hp.2.trans hA))
    · intro T _
      exact sdiff_union_inter T A
    · rintro ⟨U,V⟩ hp
      simp only [mem_product, mem_powerset] at hp
      have hu := hp.1
      have hv := hp.2
      ext x <;> simp only [mem_union, mem_sdiff, mem_inter] <;>
        grind
    · intro T _
      rw [sdiff_union_inter]
  rw [split]
  refine sum_congr rfl fun U hU => ?_
  rw [sum_congr (s₂ := A.powerset) (g := fun V => G U V.card) rfl
    (fun V hV => h U (mem_powerset.mp hU) V (mem_powerset.mp hV)), sum_powerset]
  exact sum_congr rfl fun l _ => by rw [sum_powersetCard, nsmul_eq_mul]

end PrimeGapChains
