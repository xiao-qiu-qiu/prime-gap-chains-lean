import ShiftLoss
import PreSieveCount

open Finset Real
open scoped Classical
noncomputable section
namespace PrimeGapChains.ShiftModel

variable {ι : Type*} [Fintype ι]

def tuples (ι : Type*) [Fintype ι] (X : ℝ) (E : Finset ℕ) : Finset (Option ι → ℕ) :=
  (divisorBox ι X 0.0000005 ×ˢ E).image fun p => extendTuple p.1 p.2

theorem sum_tuples (X : ℝ) (E : Finset ℕ) (F : (Option ι → ℕ) → ℝ) :
    ∑ q ∈ tuples ι X E, F q =
      ∑ g ∈ divisorBox ι X 0.0000005, ∑ e ∈ E, F (extendTuple g e) := by
  rw [tuples,sum_image, sum_product]
  intro p _ q _ he
  exact Prod.ext (funext fun i => congrFun he (some i)) (congrFun he none)

theorem tuple_support {X : ℝ} {E : Finset ℕ} (hx : 0 < X)
    (he : ∀ e ∈ E, Squarefree e ∧ (e : ℝ) ≤ X ^ (0.00000025 : ℝ)) :
    ∀ q ∈ tuples ι X E, (∀ i, Squarefree (q i)) ∧
      ((∏ i, q i : ℕ) : ℝ) ≤ X ^ (0.00000075 : ℝ) := by
  intro q hq
  obtain ⟨⟨g,e⟩,h,rfl⟩ := mem_image.mp hq
  obtain ⟨hg,hen⟩ := mem_product.mp h
  obtain ⟨hs,hb⟩ := mem_divisorBox.mp hg
  obtain ⟨he,he'⟩ := he e hen
  constructor
  · rintro (_|i)
    · exact he
    · exact hs i
  · simp only [Fintype.prod_option,extendTuple_none,extendTuple_some,Nat.cast_mul]
    refine (mul_le_mul he' hb (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← rpow_add hx]
    norm_num

def model (X : ℝ) (a b : ℕ) (u : ι → ℕ) (G : (ι → ℝ) → ℝ)
    (E : Finset ℕ) (v : ℕ → ℝ) : ℝ :=
  (1 / X) * ∑ g ∈ divisorBox ι X 0.0000005, divisorCoeff X G g *
    ∑ e ∈ E, v e * markedTupleMain X (extendTuple g e) (extendTuple u b) a

theorem shift_approximation {X w M : ℝ} {a b d J : ℕ} {u : ι → ℕ} {G : (ι → ℝ) → ℝ}
    {E : Finset ℕ} {v : ℕ → ℝ} (hx : 2 ≤ X) (hl : 1 ≤ log X)
    (ha : (a : ℝ) ≤ w) (hb : (b : ℝ) ≤ w) (hab : a ≠ b)
    (hu : ∀ i, (u i : ℝ) ≤ w) (hub : ∀ i, u i ≠ b)
    (hs : simplexSupport 0.0000005 G) (hG : ∀ t, |G t| ≤ M)
    (he : ∀ e ∈ E, Squarefree e ∧ (∀ p ∈ e.primeFactors, (p : ℝ) ≤ w) ∧ |v e| ≤ 1)
    (hpre : ∀ m : ℕ, 0 < m →
      |(if preSieved w m then (1 : ℝ) else 0) - (∑ e ∈ E, if e ∣ m then v e else 0)| ≤
        ∑ e ∈ E, if e ∣ m ∧ J ≤ e.primeFactors.card then (1 : ℝ) else 0)
    (hd : Squarefree d) (hdp : ∀ p ∈ d.primeFactors, w < (p : ℝ)) :
    |shiftMeasure X w a b (divisorSum X G u) d - model X a b u G E v / d.totient| ≤
      M * ((1 / X) * ∑ q ∈ tuples ι X E, loss X a b (extendTuple u b) J d q) := by
  have hX : 0 < X := by linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans (hG 0)
  rw [shiftMeasure_eq (by linarith : 1 < X) hs,model,mul_div_assoc,sum_div,
    ← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / X),← sum_sub_distrib,
    mul_left_comm M,sum_tuples]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g hg => ?_)
  rw [mul_div_assoc,← mul_sub,abs_mul]
  refine mul_le_mul (coeff_bound hG hg) ?_ (abs_nonneg _) hM
  have ht := shiftPreCount_le (X := X) hpre a b u g d
  refine (abs_sub_le _ (∑ e ∈ E, v e * markedTupleCount X (extendTuple (extendTuple g e) d)
    (extendTuple (extendTuple u b) b) a) _).trans ?_
  rw [sum_div,← sum_sub_distrib]
  refine (add_le_add ht (abs_sum_le_sum_abs _ _)).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun e hen => ?_
  rw [mul_div_assoc]
  obtain ⟨he,hep,hv⟩ := he e hen
  exact loss_bound hx hl ha hb hab hu hub hd he (mem_divisorBox.mp hg).1 hdp hep hv

end PrimeGapChains.ShiftModel
