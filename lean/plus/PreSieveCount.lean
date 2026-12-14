import PreSieve
import SiftDefect
import ShiftModel
import ArithmeticReduction

open Finset
open scoped Classical
noncomputable section
namespace PrimeGapChains

def shiftMeasure (X w : ℝ) (a b : ℕ) (F : ℕ → ℝ) (d : ℕ) : ℝ :=
  (1 / X) * ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊ with
    preSieved w (n+b) ∧ (n+a).Prime ∧ d ∣ n+b, F n

theorem siftDefect_eq (X w : ℝ) (a b : ℕ) (F : ℕ → ℝ) (d : ℕ) :
    siftDefect X w a b F d =
      shiftMeasure X w a b F d - shiftMeasure X w a b F 1 / d.totient := by
  unfold siftDefect shiftMeasure
  rw [mul_div_assoc,← mul_sub, sum_filter, sum_filter, sum_div,← sum_sub_distrib]
  refine congrArg (fun t : ℝ => 1 / X * t) (sum_congr rfl fun n _ => ?_)
  unfold primeMark
  dsimp only
  by_cases hp : preSieved w (n+b) <;> by_cases ha : (n+a).Prime <;>
    by_cases hd : d ∣ n+b <;> simp [hp,ha,hd] <;> ring

variable {ι : Type*} [Fintype ι] {X w : ℝ}

def shiftPreCount (X w : ℝ) (a b : ℕ) (u g : ι → ℕ) (d : ℕ) : ℝ :=
  #{m ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊ |
    DivisorSystem univ g u m ∧ preSieved w (m+b) ∧ (m+a).Prime ∧ d ∣ m+b}

theorem shiftMeasure_eq {G : (ι → ℝ) → ℝ} (hx : 1 < X) (hs : simplexSupport 0.0000005 G)
    (a b : ℕ) (u : ι → ℕ) (d : ℕ) :
    shiftMeasure X w a b (divisorSum X G u) d =
      (1 / X) * ∑ g ∈ divisorBox ι X 0.0000005, divisorCoeff X G g * shiftPreCount X w a b u g d :=
  congrArg (fun t : ℝ => 1 / X * t)
    (divisorSum_count hx hs u (fun n => preSieved w (n+b) ∧ (n+a).Prime ∧ d ∣ n+b))

theorem shiftPreCount_le {E : Finset ℕ} {v : ℕ → ℝ} {J : ℕ}
    (hpre : ∀ m : ℕ, 0 < m →
      |(if preSieved w m then (1 : ℝ) else 0) - (∑ e ∈ E, if e ∣ m then v e else 0)| ≤
        ∑ e ∈ E, if e ∣ m ∧ J ≤ e.primeFactors.card then (1 : ℝ) else 0)
    (a b : ℕ) (u g : ι → ℕ) (d : ℕ) :
    |shiftPreCount X w a b u g d -
      (∑ e ∈ E, v e * markedTupleCount X (extendTuple (extendTuple g e) d)
        (extendTuple (extendTuple u b) b) a)| ≤
      ∑ e ∈ E, if J ≤ e.primeFactors.card then
        markedTupleCount X (extendTuple (extendTuple g e) d) (extendTuple (extendTuple u b) b) a
        else 0 := by
  let S := (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter fun m =>
    DivisorSystem univ g u m ∧ (m+a).Prime ∧ d ∣ m+b
  have hbase : shiftPreCount X w a b u g d =
      ∑ m ∈ S, if preSieved w (m+b) then (1 : ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    unfold shiftPreCount S
    rw [filter_filter]
    congr 2
    ext m
    simp only [mem_filter]
    tauto
  have he (e : ℕ) : markedTupleCount X (extendTuple (extendTuple g e) d)
      (extendTuple (extendTuple u b) b) a = ((S.filter fun m => e ∣ m+b).card : ℝ) := by
    unfold markedTupleCount S
    rw [filter_filter]
    congr 2
    ext m
    simp only [mem_filter,ShiftModel.extend_system]
    tauto
  have hsum (z : ℕ → ℝ) :
      (∑ e ∈ E, z e * markedTupleCount X (extendTuple (extendTuple g e) d)
        (extendTuple (extendTuple u b) b) a) =
      ∑ m ∈ S, ∑ e ∈ E, if e ∣ m+b then z e else 0 := by
    rw [sum_comm (s := S)]
    refine sum_congr rfl fun e _ => ?_
    rw [he,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have htail :
      (∑ e ∈ E, if J ≤ e.primeFactors.card then
        markedTupleCount X (extendTuple (extendTuple g e) d) (extendTuple (extendTuple u b) b) a
        else 0) =
      ∑ m ∈ S, ∑ e ∈ E, if e ∣ m+b ∧ J ≤ e.primeFactors.card then (1 : ℝ) else 0 := by
    simp_rw [ite_and]
    rw [← hsum (fun e => if J ≤ e.primeFactors.card then 1 else 0)]
    simp [ite_mul]
  rw [hbase,hsum v,htail,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => hpre _ ?_)
  exact Nat.add_pos_left ((Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hm).1).1) b

end PrimeGapChains
