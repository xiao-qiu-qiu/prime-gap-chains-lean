import SlotSum
import DeletionCoefficients
import TensorMoment

/-! Deleting prime shifts in a finite weighted sum of colored slot assignments. -/

open Finset
noncomputable section
namespace PrimeGapChains

variable {J κ : Type*} [Fintype J] [DecidableEq J]

def slotWeight (color : J → κ) (B : κ → Finset ℕ) (G : J → ℝ → ℝ) (d : J → ℕ)
    (c : (J → ℕ) → ℝ) (X : ℝ) (n : ℕ) : ℝ :=
  ∑ r ∈ degreeBox d, c r * slotSum color B (fun j a => channelSum X (G j) n a) r

variable {d : J → ℕ} {c : (J → ℕ) → ℝ}

theorem deleteCoeff_outside (T : Finset J) (hc : ∀ r ∉ degreeBox d, c r = 0) :
    ∀ r ∉ degreeBox d, deleteCoeff T c r = 0 := by
  intro r hr
  rw [deleteCoeff, hc r hr, zero_add]
  exact sum_eq_zero fun i _ => hc _ (fun h => hr (mem_degreeBox.mpr fun j =>
    (Nat.le_add_right (r j) _).trans (mem_degreeBox.mp h j)))

private theorem degree_shift_sum (i : J) (f : (J → ℕ) → ℝ)
    (hc : ∀ r ∉ degreeBox d, c r = 0) :
    (∑ r ∈ degreeBox d with 0 < r i, c r * f (r - Pi.single i 1)) =
    ∑ r ∈ degreeBox d, c (r + Pi.single i 1) * f r := by
  let e : J → ℕ := Pi.single i 1
  have hsub (r : J → ℕ) (h : 0 < r i) : r - e + e = r := by
    funext j
    by_cases hj : j = i
    · simp [e, hj, Nat.sub_add_cancel h]
    · simp [e, hj]
  let A := (degreeBox d).filter fun r => r + e ∈ degreeBox d
  refine Eq.trans (b := ∑ r ∈ A, c (r + e) * f r) ?_ ?_
  · refine sum_bij' (fun r _ => r - e) (fun r _ => r + e) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hr, hi⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨mem_degreeBox.mpr (fun j =>
        (Nat.sub_le (r j) (e j)).trans (mem_degreeBox.mp hr j)), (hsub r hi).symm ▸ hr⟩
    · intro r hr
      exact mem_filter.mpr ⟨(mem_filter.mp hr).2, by simp [e]⟩
    · exact fun r hr => hsub r (mem_filter.mp hr).2
    · intro r _
      funext j
      exact Nat.add_sub_cancel _ _
    · intro r hr
      rw [hsub r (mem_filter.mp hr).2]
  · apply sum_subset (filter_subset _ _)
    intro r hr hn
    rw [hc _ (fun h => hn (mem_filter.mpr ⟨hr, h⟩)), zero_mul]

theorem sum_deleteCoeff (T : Finset J) (f : (J → ℕ) → ℝ)
    (hc : ∀ r ∉ degreeBox d, c r = 0) :
    (∑ r ∈ degreeBox d, c r * (f r + ∑ i ∈ T with 0 < r i, f (r - Pi.single i 1))) =
      ∑ r ∈ degreeBox d, deleteCoeff T c r * f r := by
  simp only [deleteCoeff, mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
  congr 1
  simp_rw [sum_filter]
  rw [sum_comm, sum_comm (s := degreeBox d) (t := T)]
  exact sum_congr rfl fun i _ => by
    rw [← sum_filter]
    exact degree_shift_sum i f hc

variable [DecidableEq κ] {B : κ → Finset ℕ} {G : J → ℝ → ℝ}
  {X : ℝ} {n a b : ℕ} {k : κ}

theorem slotWeight_erase (color : J → κ) (hB : Pairwise (fun j k => Disjoint (B j) (B k)))
    (ha : a ∈ B k) (hX : 1 < X) (hn : X < n) (hp : (n + a).Prime)
    (h₀ : ∀ j, G j 0 = 1) (hG : ∀ j t, 1 ≤ t → G j t = 0)
    (hc : ∀ r ∉ degreeBox d, c r = 0) :
    slotWeight color B G d c X n =
      slotWeight color (fun j => (B j).erase a) G d
        (deleteCoeff (univ.filter fun i => color i = k) c) X n := by
  have hv (j : J) : channelSum X (G j) n a = 1 :=
    channelSum_prime hX hn hp le_rfl (hG j) (h₀ j)
  unfold slotWeight
  rw [← sum_deleteCoeff _ _ hc]
  refine sum_congr rfl fun r _ => congrArg (fun y => c r * y) ?_
  rw [filter_filter]
  exact slotSum_erase color r hB ha hv

theorem slotWeight_erase_two (color : J → κ) (hB : Pairwise (fun j k => Disjoint (B j) (B k)))
    (ha : a ∈ B k) (hb : b ∈ B k) (hab : a ≠ b) (hX : 1 < X) (hn : X < n)
    (hpa : (n + a).Prime) (hpb : (n + b).Prime)
    (h₀ : ∀ j, G j 0 = 1) (hG : ∀ j t, 1 ≤ t → G j t = 0)
    (hc : ∀ r ∉ degreeBox d, c r = 0) :
    slotWeight color B G d c X n =
      slotWeight color (fun j => ((B j).erase a).erase b) G d
        ((deleteCoeff (univ.filter fun i => color i = k))^[2] c) X n := by
  have hB' : Pairwise (fun j k => Disjoint ((B j).erase a) ((B k).erase a)) :=
    fun _ _ h => (hB h).mono (erase_subset _ _) (erase_subset _ _)
  rw [slotWeight_erase color hB ha hX hn hpa h₀ hG hc]
  exact slotWeight_erase color hB' (mem_erase.mpr ⟨hab.symm, hb⟩) hX hn hpb h₀ hG
    (deleteCoeff_outside _ hc)

end PrimeGapChains
