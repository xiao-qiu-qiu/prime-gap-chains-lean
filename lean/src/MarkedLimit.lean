import MarkedSquare
import SlotExpansion
import SlotLimit

open Filter Finset Function
open scoped Classical ContDiff Topology
noncomputable section
namespace PrimeGapChains
open SlotPattern

variable {J κ A P : Type*} [Fintype J] [DecidableEq J] [Fintype κ] [Fintype A]
    [Fintype P] [DecidableEq P]
    {G : J → ℝ → ℝ} {b : J → ℝ} {F : ℝ → ℝ} {r : ℝ} {d : J → ℕ}
    {B : ℝ → κ → Finset ℕ} {ξ : κ → ℝ} {color : J → κ}

omit [Fintype J] [DecidableEq J] in
private theorem tests_data (n k : J → ℕ) (P : Type*) (hG : TensorData G b)
    (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (hv : ∀ t, r ≤ t → F t = 0)
    (hz : deriv F 0 = 0) :
    TensorData (tests n k P G F) (tests n k P b r) := by
  constructor
  · rintro ((i|x)|(j|y))
    exacts [hG.smooth _,hf,hG.smooth _,hf]
  · rintro ((i|x)|(j|y))
    exacts [hG.compact _,hc,hG.compact _,hc]
  · rintro ((i|x)|(j|y))
    exacts [hG.vanish _,hv,hG.vanish _,hv]
  · rintro ((i|x)|(j|y))
    exacts [hG.flat _,hz,hG.flat _,hz]

private theorem tests_budget (P : Type*) [Fintype P] (hb : ∀ i, 0 < b i)
    (hs : 2 * (∑ i, (d i : ℝ) * b i) + 2 * Fintype.card P * r < 1/2)
    {n k : J → ℕ} (hn : n ∈ degreeBox d) (hk : k ∈ degreeBox d) :
    ∑ i, tests n k P b r i < 1/2 := by
  have hle (l : J → ℕ) (hl : l ∈ degreeBox d) :
      (∑ i, (l i : ℝ) * b i) ≤ ∑ i, (d i : ℝ) * b i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_degreeBox.mp hl i)) (hb i).le
  simp only [Fintype.sum_sum_type, tests, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma,
    sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  linarith [hle n hn,hle k hk]

private def slotCross (X : ℝ) (B : κ → Finset ℕ) (color : J → κ) (aux : A → κ)
    (e : P → A) (m : Option A) (G : J → ℝ → ℝ) (F : ℝ → ℝ) (n k : J → ℕ) : ℝ :=
  (1 / X) * ∑ z ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
    ∑ w ∈ Fintype.piFinset (B ∘ aux) with Injective w,
      primeMark (m.map w) z * (∏ i : P, channelSum X F z (w (e i))) ^ 2 *
        slotSum color (fun c => B c \ univ.image w) (fun j t => channelSum X (G j) z t) n *
        slotSum color (fun c => B c \ univ.image w) (fun j t => channelSum X (G j) z t) k

omit [Fintype κ] [DecidableEq P] in
private theorem expand_marked (X : ℝ) (B : κ → Finset ℕ) (color : J → κ) (aux : A → κ)
    (e : P → A) (m : Option A) (G : J → ℝ → ℝ) (F : ℝ → ℝ) (d : J → ℕ)
    (c : (J → ℕ) → ℝ) :
    dyadicMean X (markedSquare color B G d c aux e m F X) =
      ∑ n ∈ degreeBox d, ∑ k ∈ degreeBox d,
        c n * c k * slotCross X B color aux e m G F n k := by
  unfold dyadicMean markedSquare slotWeight slotCross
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

theorem tendsto_markedSquare (hB : Regions B ξ) (aux : A → κ)
    (e : P → A) (m : Option A) (he : Injective e)
    (hcover : ∀ a, (∃ y, e y = a) ∨ a ∈ m) (hfresh : ∀ a ∈ m, ∀ y, e y ≠ a)
    (hG : TensorData G b) (hb : ∀ i, 0 < b i)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ t, 0 < t → deriv (G i) t * deriv (G j) t = 0)
    (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (hv : ∀ t, r ≤ t → F t = 0)
    (hz : deriv F 0 = 0)
    (hs : 2 * (∑ i, (d i : ℝ) * b i) + 2 * Fintype.card P * r < 1/2)
    (c : (J → ℕ) → ℝ) :
    Tendsto (fun X => dyadicMean X (markedSquare color (B X) G d c aux e m F X))
      atTop (𝓝 (coeffMass (fun i => ξ (color i) * energy (G i)) d c * extraMoment P aux ξ F)) := by
  let w (i) := ξ (color i) * energy (G i)
  have hlim (n : J → ℕ) (hn : n ∈ degreeBox d) (k : J → ℕ) (hk : k ∈ degreeBox d) :
      Tendsto (fun X => slotCross X (B X) color aux e m G F n k) atTop
        (𝓝 (if n = k then boxMass w n * extraMoment P aux ξ F else 0)) := by
    have hu := tests_budget P hb hs hn hk
    have ht := tendsto_slots ξ hB aux m he hcover hfresh horth
      (tests_data n k P hG hf hc hv hz) (hu.trans (by norm_num)) (fun _ _ => hu)
    apply ht.congr'
    exact Eventually.of_forall fun X => slot_expansion X (B X) color aux e m G F n k
  have ht := tendsto_finsetSum (degreeBox d) (fun n hn =>
    tendsto_finsetSum (degreeBox d) fun k hk => (hlim n hn k hk).const_mul (c n * c k))
  simp_rw [expand_marked]
  convert ht using 2
  rw [coeffMass, sum_mul]
  apply sum_congr rfl
  intro n hn
  rw [sum_eq_single_of_mem n hn]
  · simp only [↓reduceIte, w]
    ring
  · intro k _ hk
    simp [Ne.symm hk]

end PrimeGapChains
