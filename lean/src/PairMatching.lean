import TensorMoment

open Finset MeasureTheory Function
open scoped Classical
noncomputable section
namespace PrimeGapChains

def crossEnergy (f g : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), deriv f t * deriv g t

theorem crossEnergy_zero {f g : ℝ → ℝ}
    (h : ∀ t, 0 < t → deriv f t * deriv g t = 0) : crossEnergy f g = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun t ht => h t ht

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {b : L ⊕ R → ℕ}

structure TwoLists (b : L ⊕ R → ℕ) : Prop where
  left : Injective (fun i => b (.inl i))
  right : Injective (fun j => b (.inr j))

namespace TwoLists

theorem fiber (h : TwoLists b) {i : L} {j : R} (he : b (.inl i) = b (.inr j)) :
    univ.filter (fun x => b x = b (.inl i)) = {Sum.inl i, Sum.inr j} := by
  ext x
  cases x with
  | inl x =>
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Sum.inl.injEq,
      Sum.inl_ne_inr, or_false]
    exact h.left.eq_iff
  | inr x =>
    rw [he]
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Sum.inr.injEq,
      Sum.inr_ne_inl, false_or]
    exact h.right.eq_iff

private theorem fibers (h : TwoLists b) (y : ℕ) (hy : y ∈ univ.image b) :
    #{x | b x = y} = 1 ∨
      (∃ i j, b (.inl i) = y ∧ b (.inr j) = y ∧ #{x | b x = y} = 2) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  cases i with
  | inl i =>
    by_cases ht : ∃ j, b (.inl i) = b (.inr j)
    · obtain ⟨j,he⟩ := ht
      exact Or.inr ⟨i,j,rfl,he.symm,by rw [h.fiber he]; simp⟩
    left
    rw [card_eq_one]
    refine ⟨.inl i,?_⟩
    ext x
    cases x with
    | inl x => simpa using (show b (.inl x) = b (.inl i) ↔ x = i from h.left.eq_iff)
    | inr x => simp [show b (.inr x) ≠ b (.inl i) from fun e => ht ⟨x,e.symm⟩]
  | inr j =>
    by_cases ht : ∃ i, b (.inl i) = b (.inr j)
    · obtain ⟨i,he⟩ := ht
      exact Or.inr ⟨i,j,he,rfl,by rw [← he,h.fiber he]; simp⟩
    left
    rw [card_eq_one]
    refine ⟨.inr j,?_⟩
    ext x
    cases x with
    | inl x => simp [show b (.inl x) ≠ b (.inr j) from fun e => ht ⟨x,e⟩]
    | inr x => simpa using (show b (.inr x) = b (.inr j) ↔ x = j from h.right.eq_iff)

variable {G : L ⊕ R → ℝ → ℝ} {ρ : L ⊕ R → ℝ}
    {Φ : SchwartzMap (Frequency (L ⊕ R)) ℂ}

theorem nonzero (h : TwoLists b) (hG : TensorData G ρ)
    (hf : ∀ x, (tensorWeight G x : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x))
    (hn : poleConstant Φ b ≠ 0) :
    (∀ i, ∃ j, b (.inl i) = b (.inr j)) ∧
    (∀ j, ∃ i, b (.inl i) = b (.inr j)) ∧
    ∀ i j, b (.inl i) = b (.inr j) → crossEnergy (G (.inl i)) (G (.inr j)) ≠ 0 := by
  have hd (i) := (hG.smooth i).differentiable (by simp)
  have hle (y) (hy : y ∈ univ.image b) : #{x | b x = y} ≤ 2 := by
    rcases h.fibers y hy with h1 | ⟨_,_,_,_,h2⟩ <;> omega
  have hp (y) (hy : y ∈ univ.image b) :
      ∃ i j, b (.inl i) = y ∧ b (.inr j) = y ∧ #{x | b x = y} = 2 := by
    refine (h.fibers y hy).resolve_left fun h1 => hn ?_
    exact poleConstant_tensor_singleton hd hf hle hG.flat ⟨y,hy,h1⟩
  refine ⟨fun i => ?_, fun j => ?_, fun i j he => ?_⟩
  · obtain ⟨_,j,_,hj,_⟩ := hp _ (mem_image_of_mem b (mem_univ (.inl i)))
    exact ⟨j,hj.symm⟩
  · obtain ⟨i,_,hi,_,_⟩ := hp _ (mem_image_of_mem b (mem_univ (.inr j)))
    exact ⟨i,hi⟩
  have heq (y) (hy : y ∈ univ.image b) : #{x | b x = y} = 2 := by
    obtain ⟨_,_,_,_,h2⟩ := hp y hy
    exact h2
  rw [poleConstant_tensor_pairs hd hf heq] at hn
  have hv := prod_ne_zero_iff.mp hn _ (mem_image_of_mem b (mem_univ (.inl i)))
  simpa [h.fiber he, crossEnergy] using hv

theorem value (h : TwoLists b) (hG : TensorData G ρ)
    (hf : ∀ x, (tensorWeight G x : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x))
    (hl : ∀ i, ∃ j, b (.inl i) = b (.inr j))
    (hr : ∀ j, ∃ i, b (.inl i) = b (.inr j))
    (he : ∀ i j, b (.inl i) = b (.inr j) → G (.inl i) = G (.inr j)) :
    poleConstant Φ b = ∏ i : L, energy (G (.inl i)) := by
  have hd (i) := (hG.smooth i).differentiable (by simp)
  have hs (y) (hy : y ∈ univ.image b) : ∃ i, b (.inl i) = y := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    cases i with
    | inl i => exact ⟨i,rfl⟩
    | inr j => exact hr j
  have hpair (y) (hy : y ∈ univ.image b) : #{x | b x = y} = 2 := by
    obtain ⟨i,rfl⟩ := hs y hy
    obtain ⟨j,hj⟩ := hl i
    rw [h.fiber hj]
    simp
  rw [poleConstant_tensor_pairs hd hf hpair]
  symm
  refine prod_bij (fun i _ => b (.inl i)) (fun i _ => mem_image_of_mem b (mem_univ _))
    (fun _ _ _ _ e => h.left e) ?_ ?_
  · intro y hy
    obtain ⟨i,rfl⟩ := hs y hy
    exact ⟨i,mem_univ _,rfl⟩
  · intro i _
    obtain ⟨j,hj⟩ := hl i
    simp [h.fiber hj, energy, ← he i j hj, sq]

end TwoLists
end PrimeGapChains
