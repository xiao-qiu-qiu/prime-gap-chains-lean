import TupleError
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open Finset Real ArithmeticFunction
open scoped Classical
noncomputable section
namespace PrimeGapChains

variable {ι : Type*} [Fintype ι]

def logCoords (X : ℝ) (d : ι → ℕ) : ι → ℝ := fun i => Real.log (d i) / Real.log X

def divisorCoeff (X : ℝ) (F : (ι → ℝ) → ℝ) (d : ι → ℕ) : ℝ :=
  (∏ i, (moebius (d i) : ℝ)) * F (logCoords X d)

def divisorSum (X : ℝ) (F : (ι → ℝ) → ℝ) (b : ι → ℕ) (m : ℕ) : ℝ :=
  ∑ d ∈ Fintype.piFinset (fun i => (m + b i).divisors), divisorCoeff X F d

def simplexSupport (s : ℝ) (F : (ι → ℝ) → ℝ) : Prop :=
  ∀ x, (∀ i, 0 ≤ x i) → F x ≠ 0 → ∑ i, x i ≤ s

def divisorBox (ι : Type*) [Fintype ι] (X s : ℝ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι => Icc 1 ⌊X ^ s⌋₊).filter fun d =>
    (∀ i, Squarefree (d i)) ∧ ((∏ i, d i : ℕ) : ℝ) ≤ X ^ s

theorem mem_divisorBox {X s : ℝ} {d : ι → ℕ} : d ∈ divisorBox ι X s ↔
    (∀ i, Squarefree (d i)) ∧ ((∏ i, d i : ℕ) : ℝ) ≤ X ^ s := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  have hp : 0 < ∏ i, d i := prod_pos fun i _ => Nat.pos_of_ne_zero (h.1 i).ne_zero
  exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (h.1 i).ne_zero,
    (Nat.le_of_dvd hp (dvd_prod_of_mem d (mem_univ i))).trans (Nat.le_floor h.2)⟩

theorem coeff_supported {X s : ℝ} {F : (ι → ℝ) → ℝ} {d : ι → ℕ}
    (hx : 1 < X) (hs : simplexSupport s F) (hd : divisorCoeff X F d ≠ 0) :
    d ∈ divisorBox ι X s := by
  obtain ⟨hμ,hf⟩ := mul_ne_zero_iff.mp hd
  have hsq : ∀ i, Squarefree (d i) := by
    intro i
    apply moebius_ne_zero_iff_squarefree.mp
    exact_mod_cast (prod_ne_zero_iff.mp hμ i (mem_univ i))
  have hp (i : ι) : 1 ≤ (d i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (hsq i).ne_zero
  have hl := log_pos hx
  have ht := hs _ (fun i => div_nonneg (log_nonneg (hp i)) hl.le) hf
  simp only [← sum_div] at ht
  refine mem_divisorBox.mpr ⟨hsq,?_⟩
  rw [Nat.cast_prod, ← log_le_log_iff (prod_pos fun i _ => zero_lt_one.trans_le (hp i))
    (Real.rpow_pos_of_pos (zero_lt_one.trans hx) s), Real.log_prod (fun i _ =>
      (zero_lt_one.trans_le (hp i)).ne'), log_rpow (zero_lt_one.trans hx)]
  exact (div_le_iff₀ hl).mp ht

theorem divisorSum_box {X s : ℝ} {F : (ι → ℝ) → ℝ} (hx : 1 < X) (hs : simplexSupport s F)
    (b : ι → ℕ) {m : ℕ} (hm : 0 < m) :
    divisorSum X F b m = ∑ d ∈ divisorBox ι X s,
      if DivisorSystem univ d b m then divisorCoeff X F d else 0 := by
  rw [← sum_filter]
  unfold divisorSum
  apply Eq.symm
  refine sum_subset ?_ ?_
  · intro d hd
    have h := (mem_filter.mp hd).2
    exact Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨h i (mem_univ i),by omega⟩
  · intro d hd hnot
    by_contra h
    exact hnot (mem_filter.mpr ⟨coeff_supported hx hs h,fun i _ =>
      (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hd i)).1⟩)

theorem coeff_bound {X s M : ℝ} {F : (ι → ℝ) → ℝ} {d : ι → ℕ}
    (hF : ∀ x, |F x| ≤ M) (hd : d ∈ divisorBox ι X s) : |divisorCoeff X F d| ≤ M := by
  rw [divisorCoeff,abs_mul,Finset.abs_prod]
  have he : ∀ i ∈ (univ : Finset ι), |(moebius (d i) : ℝ)| = 1 := fun i _ => by
    exact_mod_cast abs_moebius_eq_one_of_squarefree ((mem_divisorBox.mp hd).1 i)
  rw [prod_eq_one he,one_mul]
  exact hF _

end PrimeGapChains
