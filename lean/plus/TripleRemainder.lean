import TripleTensor
import TripleMoment

open Finset Filter Function
open scoped Classical Topology
noncomputable section
namespace PrimeGapChains.TripleSieve
open PatternSplit SlotPattern

set_option maxRecDepth 4000

variable {J κ : Type*} [Fintype J] [DecidableEq J] (T : TripleSieve)
    {color : J → κ} {G : J → ℝ → ℝ} {b : J → ℝ} {d n m : J → ℕ}
    {B : ℝ → κ → Finset ℕ} {ξ : κ → ℝ}

private theorem rect_small (hb : ∀ i, 0 < b i)
    (hs : 2 * (∑ i, (d i : ℝ) * b i) < 0.0000005)
    (hn : n ∈ degreeBox d) (hm : m ∈ degreeBox d) (r s : TripleIndex) :
    (∀ i, rectangle n m b (T.u r) (T.v r) (T.u s) (T.v s) i ≤ 0.16) ∧
    (∑ i, rectangle n m b (T.u r) (T.v r) (T.u s) (T.v s) i) ≤ 0.4660005 := by
  have hle (l : J → ℕ) (hl : l ∈ degreeBox d) :
      (∑ i, (l i : ℝ) * b i) ≤ ∑ i, (d i : ℝ) * b i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_degreeBox.mp hl i)) (hb i).le
  have hslot (l : J → ℕ) (hl : l ∈ degreeBox d) (i : Slot l) : b i.1 ≤ 0.16 := by
    have h1 : (1 : ℝ) ≤ l i.1 := by exact_mod_cast Nat.zero_lt_of_lt i.2.isLt
    have h := single_le_sum (f := fun j => (l j : ℝ) * b j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hb j).le) (mem_univ i.1)
    linarith [hle l hl, le_mul_of_one_le_left (hb i.1).le h1]
  constructor
  · rintro ((i|(_|_))|(j|(_|_)))
    exacts [hslot n hn i,T.u_le r,T.v_le r,hslot m hm j,T.u_le s,T.v_le s]
  · simp only [Fintype.sum_sum_type, rectangle, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma,
      sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Fintype.sum_bool,
      Bool.false_eq_true, ↓reduceIte]
    linarith [hle n hn,hle m hm,T.uv r,T.uv s]

def countError (X : ℝ) (z a : ℕ) := tripleCount X (z+a) - tripleDensity X

theorem rect_error_zero (hB : Regions B ξ) (hG : TensorData G b) (hb : ∀ i, 0 < b i)
    (hs : 2 * (∑ i, (d i : ℝ) * b i) < 0.0000005)
    (hn : n ∈ degreeBox d) (hm : m ∈ degreeBox d)
    (color : J → κ) (a : κ) (r s : TripleIndex) :
    Tendsto (fun X => T.rectCrossWith X (B X) color a G r s n m (countError X))
      atTop (𝓝 0) := by
  obtain ⟨hu,hv⟩ := T.rect_small hb hs hn hm r s
  have ht := tripleTensor_sum_zero hB (Sum.elim (colors n m color) (fun _ : Bool => a))
    (source n m id) (.inr true) (fun v => Fresh (Setoid.ker v) ∧ separate (base (Setoid.ker v)))
    (T.pairData hG) hu hv
  have hd := ht.div_const ((∏ j, ((n j).factorial : ℝ)) * ∏ j, ((m j).factorial : ℝ))
  rw [zero_div] at hd
  apply hd.congr'
  filter_upwards with X
  rw [← T.rect_expansion_with X (B X) color a G r s n m (countError X)]
  apply congrArg (fun v : ℝ => v / ((∏ j, ((n j).factorial : ℝ)) *
      ∏ j, ((m j).factorial : ℝ)))
  apply sum_congr _ (fun _ _ => rfl)
  ext v
  simp only [mem_filter, Fintype.mem_piFinset]

def rectError (X : ℝ) (B : κ → Finset ℕ) (color : J → κ) (a : κ) (G : J → ℝ → ℝ)
    (d : J → ℕ) (c : (J → ℕ) → ℝ) (r s : TripleIndex) :=
  (1 / X) * ∑ z ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
    ∑ w ∈ Fintype.piFinset (fun _ : Bool => B a) with Injective w,
      T.piece r X z w * T.piece s X z w * countError X z (w true) *
        slotWeight color (fun j => B j \ univ.image w) G d c X z ^ 2

private theorem expand_rectError (X : ℝ) (B : κ → Finset ℕ) (color : J → κ) (a : κ)
    (G : J → ℝ → ℝ) (d : J → ℕ) (c : (J → ℕ) → ℝ) (r s : TripleIndex) :
    T.rectError X B color a G d c r s =
      ∑ n ∈ degreeBox d, ∑ m ∈ degreeBox d,
        c n * c m * T.rectCrossWith X B color a G r s n m (countError X) := by
  unfold rectError slotWeight rectCrossWith
  simp only [sq, sum_mul, mul_sum]
  conv_lhs =>
    arg 2
    ext z
    rw [sum_comm]
    arg 2
    ext n
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  ring

private theorem expand_error (X : ℝ) (B : κ → Finset ℕ) (color : J → κ) (a : κ)
    (G : J → ℝ → ℝ) (d : J → ℕ) (c : (J → ℕ) → ℝ) :
    dyadicMean X (T.restrictedSquare color B G d c a X) -
      tripleDensity X * dyadicMean X (T.square color B G d c a X) =
      ∑ r, ∑ s, T.c r * T.c s * T.rectError X B color a G d c r s := by
  unfold dyadicMean restrictedSquare square
  rw [mul_left_comm (tripleDensity X), ← mul_sub, mul_sum, ← sum_sub_distrib]
  have he (z : ℕ) :
      (∑ w ∈ Fintype.piFinset (fun _ : Bool => B a) with Injective w,
        T.sieveSum X z (w false) (w true) ^ 2 *
          slotWeight color (fun j => B j \ univ.image w) G d c X z ^ 2 * tripleCount X (z + w true)) -
      tripleDensity X * (∑ w ∈ Fintype.piFinset (fun _ : Bool => B a) with Injective w,
        T.sieveSum X z (w false) (w true) ^ 2 *
          slotWeight color (fun j => B j \ univ.image w) G d c X z ^ 2) =
      ∑ w ∈ Fintype.piFinset (fun _ : Bool => B a) with Injective w,
        T.sieveSum X z (w false) (w true) ^ 2 * countError X z (w true) *
          slotWeight color (fun j => B j \ univ.image w) G d c X z ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    unfold countError
    ring
  simp_rw [he]
  unfold sieveSum rectError piece
  simp only [sq, sum_mul, mul_sum]
  conv_lhs =>
    arg 2
    ext z
    rw [sum_comm]
    arg 2
    ext r
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  ring

theorem restrictedSquare_error (hB : Regions B ξ) (hG : TensorData G b) (hb : ∀ i, 0 < b i)
    (hs : 2 * (∑ i, (d i : ℝ) * b i) < 0.0000005)
    (color : J → κ) (c : (J → ℕ) → ℝ) (k : κ) :
    Tendsto (fun X => dyadicMean X (T.restrictedSquare color (B X) G d c k X) -
      tripleDensity X * dyadicMean X (T.square color (B X) G d c k X)) atTop (𝓝 0) := by
  have he (r s : TripleIndex) :
      Tendsto (fun X => T.rectError X (B X) color k G d c r s) atTop (𝓝 0) := by
    have ht := tendsto_finsetSum (degreeBox d) (fun n hn =>
      tendsto_finsetSum (degreeBox d) fun m hm =>
        (T.rect_error_zero hB hG hb hs hn hm color k r s).const_mul (c n * c m))
    simp only [mul_zero, sum_const_zero] at ht
    simp_rw [expand_rectError]
    exact ht
  have ht := tendsto_finsetSum univ (fun r _ => tendsto_finsetSum univ fun s _ =>
    (he r s).const_mul (T.c r * T.c s))
  simp only [mul_zero, sum_const_zero] at ht
  simp_rw [expand_error]
  exact ht

end PrimeGapChains.TripleSieve
