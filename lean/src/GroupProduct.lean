import DivisorSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Support

/-! Combining divisor sums with disjoint coordinate blocks of arbitrary dimensions. -/

open Finset
open scoped Classical ContDiff
noncomputable section
namespace PrimeGapChains

variable {ρ : Type*} [Fintype ρ] {ι : ρ → Type*}

def groupFunction (F : ∀ r, (ι r → ℝ) → ℝ) (x : Sigma ι → ℝ) : ℝ :=
  ∏ r, F r (fun i => x ⟨r, i⟩)

variable [∀ r, Fintype (ι r)]

theorem divisorCoeff_groupFunction (X : ℝ) (F : ∀ r, (ι r → ℝ) → ℝ)
    (d : Sigma ι → ℕ) :
    divisorCoeff X (groupFunction F) d =
      ∏ r, divisorCoeff X (F r) (fun i => d ⟨r, i⟩) := by
  unfold divisorCoeff groupFunction logCoords
  rw [Fintype.prod_sigma, prod_mul_distrib]

theorem divisorSum_groupFunction (X : ℝ) (F : ∀ r, (ι r → ℝ) → ℝ)
    (b : ∀ r, ι r → ℕ) (m : ℕ) :
    divisorSum X (groupFunction F) (fun ri => b ri.1 ri.2) m =
      ∏ r, divisorSum X (F r) (b r) m := by
  let : DecidableEq (Sigma ι) := Classical.typeDecidableEq _
  unfold divisorSum
  rw [prod_univ_sum]
  refine sum_bij' (fun d _ r i => d ⟨r, i⟩) (fun d _ ri => d ri.1 ri.2) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    exact Fintype.mem_piFinset.mpr fun r => Fintype.mem_piFinset.mpr fun i =>
      Fintype.mem_piFinset.mp hd ⟨r, i⟩
  · intro d hd
    exact Fintype.mem_piFinset.mpr fun ri =>
      Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hd ri.1) ri.2
  · intros
    rfl
  · intros
    rfl
  · exact fun d _ => divisorCoeff_groupFunction X F d

variable {F : ∀ r, (ι r → ℝ) → ℝ}

theorem simplexSupport_groupFunction {σ : ρ → ℝ} (h : ∀ r, simplexSupport (σ r) (F r)) :
    simplexSupport (∑ r, σ r) (groupFunction F) := by
  intro x hx hF
  rw [Fintype.sum_sigma]
  exact sum_le_sum fun r hr => h r _ (fun i => hx ⟨r, i⟩) (prod_ne_zero_iff.mp hF r hr)

theorem contDiff_groupFunction (h : ∀ r, ContDiff ℝ ∞ (F r)) :
    ContDiff ℝ ∞ (groupFunction F) := by
  unfold groupFunction
  apply contDiff_prod
  intro r _
  exact (h r).comp (f := fun x : Sigma ι → ℝ => fun i => x ⟨r, i⟩)
    (contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Sigma ι => ℝ) ⟨r, i⟩)

omit [∀ r, Fintype (ι r)] in
theorem hasCompactSupport_groupFunction (h : ∀ r, HasCompactSupport (F r)) :
    HasCompactSupport (groupFunction F) := by
  let join : (∀ r, ι r → ℝ) → (Sigma ι → ℝ) := fun x ri => x ri.1 ri.2
  have hc : Continuous join :=
    continuous_pi fun ri => (continuous_apply ri.2).comp (continuous_apply ri.1)
  have hk : IsCompact (Set.univ.pi fun r => tsupport (F r)) :=
    isCompact_univ_pi fun r => h r
  apply HasCompactSupport.of_support_subset_isCompact (hk.image hc)
  intro x hx
  refine ⟨fun r i => x ⟨r, i⟩, ?_, rfl⟩
  intro r _
  exact subset_tsupport _ (prod_ne_zero_iff.mp hx r (mem_univ _))

end PrimeGapChains
