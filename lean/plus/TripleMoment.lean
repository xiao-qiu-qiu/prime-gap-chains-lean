import TripleExpansion
import TripleConstruction

open Finset Filter Function
open scoped Classical Topology
noncomputable section
namespace PrimeGapChains.TripleSieve

set_option maxRecDepth 4000

variable {J κ : Type*} [Fintype J] [DecidableEq J] (T : TripleSieve)
    {color : J → κ} {G : J → ℝ → ℝ} {b : J → ℝ} {d : J → ℕ}
    {B : ℝ → κ → Finset ℕ} {ξ : κ → ℝ}

private theorem rect_budget (hb : ∀ i, 0 < b i)
    (hs : 2 * (∑ i, (d i : ℝ) * b i) + 0.466 < 1)
    {n k : J → ℕ} (hn : n ∈ degreeBox d) (hk : k ∈ degreeBox d) (r s : TripleIndex) :
    ∑ i, rectangle n k b (T.u r) (T.v r) (T.u s) (T.v s) i < 1 := by
  have hle (l : J → ℕ) (hl : l ∈ degreeBox d) :
      (∑ i, (l i : ℝ) * b i) ≤ ∑ i, (d i : ℝ) * b i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_degreeBox.mp hl i)) (hb i).le
  simp only [Fintype.sum_sum_type, rectangle, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma,
    sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Fintype.sum_bool,
    Bool.false_eq_true, ↓reduceIte]
  linarith [hle n hn,hle k hk,T.uv r,T.uv s]

def rectMean (X : ℝ) (B : κ → Finset ℕ) (color : J → κ) (a : κ) (G : J → ℝ → ℝ)
    (d : J → ℕ) (c : (J → ℕ) → ℝ) (r s : TripleIndex) :=
  (1 / X) * ∑ z ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
    ∑ w ∈ Fintype.piFinset (fun _ : Bool => B a) with Injective w,
      T.piece r X z w * T.piece s X z w *
        slotWeight color (fun j => B j \ univ.image w) G d c X z ^ 2

private theorem expand_rectMean (X : ℝ) (B : κ → Finset ℕ) (color : J → κ) (a : κ)
    (G : J → ℝ → ℝ) (d : J → ℕ) (c : (J → ℕ) → ℝ) (r s : TripleIndex) :
    T.rectMean X B color a G d c r s =
      ∑ n ∈ degreeBox d, ∑ k ∈ degreeBox d,
        c n * c k * T.rectCross X B color a G r s n k := by
  unfold rectMean slotWeight rectCross
  simp_rw [sq, sum_mul, mul_sum]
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
  refine sum_congr rfl fun k _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  ring

private theorem expand_square (X : ℝ) (B : κ → Finset ℕ) (color : J → κ) (a : κ)
    (G : J → ℝ → ℝ) (d : J → ℕ) (c : (J → ℕ) → ℝ) :
    dyadicMean X (T.square color B G d c a X) =
      ∑ r, ∑ s, T.c r * T.c s * T.rectMean X B color a G d c r s := by
  unfold dyadicMean square sieveSum rectMean piece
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

variable [Fintype κ]

theorem tendsto_rectMean (hB : Regions B ξ) (hG : TensorData G b) (hb : ∀ i, 0 < b i)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ t, 0 < t → deriv (G i) t * deriv (G j) t = 0)
    (hs : 2 * (∑ i, (d i : ℝ) * b i) + 0.466 < 1)
    (c : (J → ℕ) → ℝ) (a : κ) (r s : TripleIndex) :
    Tendsto (fun X => T.rectMean X (B X) color a G d c r s) atTop
      (𝓝 (coeffMass (fun i => ξ (color i) * energy (G i)) d c * T.pairMass ξ a r s)) := by
  let w (i) := ξ (color i) * energy (G i)
  have hlim (n : J → ℕ) (hn : n ∈ degreeBox d) (k : J → ℕ) (hk : k ∈ degreeBox d) :
      Tendsto (fun X => T.rectCross X (B X) color a G r s n k) atTop
        (𝓝 (if n = k then boxMass w n * T.pairMass ξ a r s else 0)) := by
    have hu := T.rect_budget hb hs hn hk r s
    have ht := T.tendsto_rectangles hB a horth (T.pairData hG) hu
    apply ht.congr'
    exact Eventually.of_forall fun X => T.rect_expansion X (B X) color a G r s n k
  have ht := tendsto_finsetSum (degreeBox d) (fun n hn =>
    tendsto_finsetSum (degreeBox d) fun k hk => (hlim n hn k hk).const_mul (c n * c k))
  simp_rw [expand_rectMean]
  convert ht using 2
  rw [coeffMass, sum_mul]
  apply sum_congr rfl
  intro n hn
  rw [sum_eq_single_of_mem n hn]
  · simp only [↓reduceIte, w]
    ring
  · intro k _ hk
    simp [Ne.symm hk]

/-- Unmarked mean of the two-dimensional majorant with arbitrary coefficients
on slots avoiding both auxiliary shifts. The pair of shifts is ordered. -/
theorem tendsto_square (hB : Regions B ξ) (hG : TensorData G b) (hb : ∀ i, 0 < b i)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ t, 0 < t → deriv (G i) t * deriv (G j) t = 0)
    (hs : 2 * (∑ i, (d i : ℝ) * b i) + 0.466 < 1)
    (c : (J → ℕ) → ℝ) (k : κ) :
    Tendsto (fun X => dyadicMean X (T.square color (B X) G d c k X)) atTop
      (𝓝 (coeffMass (fun i => ξ (color i) * energy (G i)) d c * ξ k ^ 2 * T.mass)) := by
  have ht := tendsto_finsetSum univ (fun r _ => tendsto_finsetSum univ fun s _ =>
    (T.tendsto_rectMean hB hG hb horth hs c k r s).const_mul (T.c r * T.c s))
  simp_rw [expand_square]
  convert ht using 2
  rw [mass, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_eq_single_of_mem r hr]
  · simp only [pairMass, ↓reduceIte]
    ring
  · intro s _ hs'
    simp [pairMass, Ne.symm hs']

end PrimeGapChains.TripleSieve
