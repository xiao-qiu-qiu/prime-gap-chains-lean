import KernelDerivative
import FourierEuler

/-! Coordinate order and block factorization for the negative mixed derivatives. -/

open Finset
open scoped ContDiff
noncomputable section

namespace PrimeGapChains

section Order

variable {α : Type*} [Fintype α] [DecidableEq α] {F : (α → ℝ) → ℝ}

theorem iterNeg_real_perm (hc : HasCompactSupport F) (hd : ContDiff ℝ ∞ F)
    {l k : List α} (h : l.Perm k) (x : α → ℝ) :
    iterNeg l (fun y => (F y : ℂ)) x = iterNeg k (fun y => (F y : ℂ)) x := by
  obtain ⟨Φ, hΦ⟩ := real_kernel_representation F hc hd
  rw [iterNeg_integral hΦ l, iterNeg_integral hΦ k]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => by
    dsimp only
    rw [(h.map (freqWeight u)).prod_eq])

def fullNeg (F : (α → ℝ) → ℝ) (x : α → ℝ) : ℂ :=
  iterNeg univ.toList (fun y => (F y : ℂ)) x

theorem iterNeg_eq_fullNeg (hc : HasCompactSupport F) (hd : ContDiff ℝ ∞ F)
    {l : List α} (hl : l.Nodup) (hall : ∀ i, i ∈ l) (x : α → ℝ) :
    iterNeg l (fun y => (F y : ℂ)) x = fullNeg F x := by
  apply iterNeg_real_perm hc hd _ x
  exact (List.perm_ext_iff_of_nodup hl (nodup_toList _)).mpr (by simp [hall])

end Order

variable {ρ : Type*} {ι : ρ → Type*} [DecidableEq ρ]

/-- Keep the order of derivatives within each block. -/
def blockList (r : ρ) : List (Sigma ι) → List (ι r)
  | [] => []
  | ⟨s, i⟩ :: l => if h : s = r then (h ▸ i) :: blockList r l else blockList r l

@[simp] theorem blockList_cons (r : ρ) (i : ι r) (l : List (Sigma ι)) :
    blockList r (⟨r, i⟩ :: l) = i :: blockList r l := by simp [blockList]

theorem blockList_cons_ne {r s : ρ} (h : s ≠ r) (i : ι s) (l : List (Sigma ι)) :
    blockList r (⟨s, i⟩ :: l) = blockList r l := by simp [blockList, h]

theorem mem_blockList (r : ρ) (i : ι r) (l : List (Sigma ι)) :
    i ∈ blockList r l ↔ (⟨r, i⟩ : Sigma ι) ∈ l := by
  induction l with
  | nil => simp [blockList]
  | cons a l ih =>
    obtain ⟨s, j⟩ := a
    by_cases h : s = r
    · subst s
      simp [ih]
    · have hn : (⟨r, i⟩ : Sigma ι) ≠ ⟨s, j⟩ := fun he => h (congrArg Sigma.fst he).symm
      simp [blockList_cons_ne h, ih, hn]

theorem nodup_blockList (r : ρ) {l : List (Sigma ι)} (hl : l.Nodup) : (blockList r l).Nodup := by
  induction l with
  | nil => simp [blockList]
  | cons a l ih =>
    obtain ⟨s, j⟩ := a
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hl
    by_cases h : s = r
    · subst s
      rw [blockList_cons, List.nodup_cons, mem_blockList]
      exact ⟨hn, ih ht⟩
    · rw [blockList_cons_ne h]
      exact ih ht

variable [∀ r, DecidableEq (ι r)]

private theorem shift_block (x : Sigma ι → ℝ) (r : ρ) (i : ι r) (t : ℝ) :
    (fun j : ι r => (x + t • Pi.single (⟨r, i⟩ : Sigma ι) 1 : Sigma ι → ℝ) ⟨r, j⟩) =
      (fun j => x ⟨r, j⟩) + t • Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · have hn : (⟨r, j⟩ : Sigma ι) ≠ ⟨r, i⟩ := by simpa using h
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hn]

private theorem shift_other (x : Sigma ι → ℝ) {r s : ρ} (h : s ≠ r) (i : ι r) (t : ℝ) :
    (fun j : ι s => (x + t • Pi.single (⟨r, i⟩ : Sigma ι) 1 : Sigma ι → ℝ) ⟨s, j⟩) =
      (fun j => x ⟨s, j⟩) := by
  funext j
  have hn : (⟨s, j⟩ : Sigma ι) ≠ ⟨r, i⟩ := fun he => h (congrArg Sigma.fst he)
  simp [Pi.single_eq_of_ne hn]

variable [Fintype ρ]

theorem iterNeg_block_product (F : ∀ r, (ι r → ℝ) → ℂ) (l : List (Sigma ι)) (x : Sigma ι → ℝ) :
    iterNeg l (fun y => ∏ r, F r (fun i => y ⟨r, i⟩)) x =
      ∏ r, iterNeg (blockList r l) (F r) (fun i => x ⟨r, i⟩) := by
  induction l generalizing x with
  | nil => simp [iterNeg, blockList]
  | cons a l ih =>
    obtain ⟨r, i⟩ := a
    let g (s : ρ) (y : ι s → ℝ) := iterNeg (blockList s l) (F s) y
    let B := ∏ s ∈ univ.erase r, g s (fun j => x ⟨s, j⟩)
    have he (t : ℝ) :
        iterNeg l (fun y => ∏ s, F s (fun j => y ⟨s, j⟩)) (x + t • Pi.single (⟨r, i⟩ : Sigma ι) 1) =
          g r ((fun j => x ⟨r, j⟩) + t • Pi.single i 1) * B := by
      rw [ih, ← mul_prod_erase _ _ (mem_univ r), shift_block]
      refine congrArg₂ (· * ·) rfl ?_
      refine prod_congr rfl fun s hs => ?_
      rw [shift_other x (ne_of_mem_erase hs)]
    rw [iterNeg]
    simp_rw [he]
    rw [deriv_mul_const_field, ← neg_mul]
    rw [← mul_prod_erase univ (fun s => iterNeg (blockList s (⟨r,i⟩ :: l)) (F s)
      (fun j => x ⟨s, j⟩)) (mem_univ r), blockList_cons, iterNeg]
    refine congrArg₂ (· * ·) rfl ?_
    refine prod_congr rfl fun s hs => ?_
    rw [blockList_cons_ne (ne_of_mem_erase hs).symm]

variable [∀ r, Fintype (ι r)]

theorem fullNeg_block_product (F : ∀ r, (ι r → ℝ) → ℝ)
    (hc : ∀ r, HasCompactSupport (F r)) (hd : ∀ r, ContDiff ℝ ∞ (F r)) (x : Sigma ι → ℝ) :
    fullNeg (fun y => ∏ r, F r (fun i => y ⟨r, i⟩)) x =
      ∏ r, fullNeg (F r) (fun i => x ⟨r, i⟩) := by
  unfold fullNeg
  simp only [Complex.ofReal_prod]
  rw [iterNeg_block_product (fun r y => (F r y : ℂ))]
  refine prod_congr rfl fun r _ => ?_
  apply iterNeg_eq_fullNeg (hc r) (hd r) (nodup_blockList r (nodup_toList _))
  intro i
  simp [mem_blockList]

end PrimeGapChains
