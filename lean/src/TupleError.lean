import TupleGrouping
import TupleCount

open Finset Filter Real
open scoped Classical
namespace PrimeGapChains

variable (ι : Type*) [Fintype ι]

theorem plain_tuple_error (A : ℕ) {s : ℝ} (hs : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (D : Finset (ι → ℕ)) (b : ι → ℕ),
      (∀ d ∈ D, ∀ i, Squarefree (d i)) → (∀ d ∈ D, ((∏ i, d i : ℕ) : ℝ) ≤ X ^ s) →
      (1 / X) * (∑ d ∈ D, |tupleCount X d b - tupleMain X d b|) ≤ C / log X ^ A := by
  let B := 2 ^ Fintype.card ι
  refine ⟨2 * 2 ^ B,by positivity,?_⟩
  filter_upwards [absorb_reuse A B hs, eventually_ge_atTop 2,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X he hx hl
  intro D b hsq hsupp
  have hx₀ : 0 < X := by linarith
  have h := group_tuples D _ hsq (supported_lcm hsq hsupp)
    (fun d => |tupleCount X d b - tupleMain X d b|) (fun _ => 2) (by intros; norm_num)
    (fun d hd => tupleCount_error b hx (hsq d hd))
  rw [← sum_mul] at h
  have hle := mul_le_mul (div_le_div_of_nonneg_right (one_le_pow₀ hl (n := 2)) hx₀.le) h
    (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  refine hle.trans ?_
  rw [← mul_assoc,mul_comm _ (2 : ℝ),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

theorem marked_tuple_error (A : ℕ) {s H : ℝ} (hs : 0 < s) (hs' : s < 1 / 2) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (D : Finset (ι → ℕ)) (b : ι → ℕ) (a : ℕ),
      (a : ℝ) ≤ H * log X → (∀ d ∈ D, ∀ i, Squarefree (d i)) →
      (∀ d ∈ D, ((∏ i, d i : ℕ) : ℝ) ≤ X ^ s) →
      log X / X * (∑ d ∈ D, |markedTupleCount X d b a - markedTupleMain X d b a|) ≤
        C / log X ^ A := by
  let B := 2 ^ Fintype.card ι
  have hs₁ : s < 1 := by linarith
  obtain ⟨C,hC,hbv⟩ := weighted_bv A B hs hs'
  refine ⟨C + H * 2 ^ B,by positivity,?_⟩
  filter_upwards [hbv, absorb_reuse A B hs₁, eventually_ge_atTop 2] with X hv he hx
  intro D b a ha hsq hsupp
  have hx₀ : 0 < X := by linarith
  have hx₁ : 1 < X := by linarith
  have hl := log_pos hx₁
  have hle : X ^ s ≤ X := by simpa using rpow_le_rpow_of_exponent_le hx₁.le hs₁.le
  have hq := supported_lcm hsq hsupp
  let E := fun d => |markedTupleCount X d b a - markedTupleMain X d b a|
  obtain ⟨r,hr,hr'⟩ := worst_residues (X := X) D E (a : ℝ) (fun d hd =>
    markedTupleCount_error b a hx (hsq d hd)
      (((Nat.cast_le.mpr (mem_Icc.mp (hq d hd)).2).trans (Nat.floor_le (by positivity))).trans hle))
  have h := group_tuples D _ hsq hq E (fun q => apError X q (r q) + a)
    (fun q _ => add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) hr'
  simp only [mul_add, sum_add_distrib, ← sum_mul] at h
  refine (mul_le_mul_of_nonneg_left h (div_nonneg hl.le hx₀.le)).trans ?_
  rw [mul_add, add_div]
  refine add_le_add (hv r (fun q _ => hr q)) ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity))
    (div_nonneg hl.le hx₀.le)).trans ?_
  convert mul_le_mul_of_nonneg_left he hH using 1 <;> ring

end PrimeGapChains
