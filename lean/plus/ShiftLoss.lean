import ShiftModel

open Finset Real
open scoped Classical
noncomputable section
namespace PrimeGapChains.ShiftModel

variable {ι : Type*} [Fintype ι]

def loss (X : ℝ) (a b : ℕ) (U : ι → ℕ) (J d : ℕ) (q : ι → ℕ) : ℝ :=
  2 * |markedTupleCount X (extendTuple q d) (extendTuple U b) a -
      markedTupleMain X (extendTuple q d) (extendTuple U b) a| +
    X * (if d.Coprime (univ.lcm q) then (0 : ℝ)
      else 1 / ((d.totient : ℝ) * (univ.lcm q).totient)) +
    X * (if J ≤ (univ.lcm q).primeFactors.card then (1 : ℝ) / (univ.lcm q).totient
      else 0) / d.totient

private theorem scalar_loss {B N T v D R : ℝ} {P Q : Prop} [Decidable P] [Decidable Q]
    (hB : 0 ≤ B) (hBT : B ≤ T) (hv : |v| ≤ 1)
    (hPQ : P → Q) (hR : R = if D = 0 then B else 0)
    (hD : D = 0 ∨ D = T) :
    (if P then N else 0) + |v * N - v * B| ≤
      2 * |N - R| + D + (if Q then T else 0) := by
  have hr : 0 ≤ R ∧ R ≤ B ∧ |R - B| ≤ D := by
    rcases hD with hd|hd
    · simp [hR,hd,hB]
    · by_cases hz : D = 0
      · simp [hR,hz,hB]
      rw [hR,ite_eq_right hz,zero_sub,abs_neg,abs_of_nonneg hB]
      exact ⟨le_rfl,hB,hd.symm ▸ hBT⟩
  have h1 : (if P then N else 0) ≤ |N - R| + (if Q then T else 0) := by
    by_cases hp : P
    · rw [ite_eq_left hp,ite_eq_left (hPQ hp)]
      linarith [le_abs_self (N - R)]
    rw [ite_eq_right hp]
    exact add_nonneg (abs_nonneg _) (ite_nonneg (hB.trans hBT) le_rfl)
  have h2 : |v * N - v * B| ≤ |N - R| + D := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans
      ((abs_sub_le N R B).trans (add_le_add le_rfl hr.2.2))
  linarith only [h1,h2]

theorem loss_bound {X w v : ℝ} {g u : ι → ℕ} {a b d e J : ℕ}
    (hx : 2 ≤ X) (hl : 1 ≤ log X)
    (ha : (a : ℝ) ≤ w) (hb : (b : ℝ) ≤ w) (hab : a ≠ b)
    (hu : ∀ i, (u i : ℝ) ≤ w) (hub : ∀ i, u i ≠ b)
    (hd : Squarefree d) (he : Squarefree e) (hg : ∀ i, Squarefree (g i))
    (hdp : ∀ p ∈ d.primeFactors, w < (p : ℝ))
    (hep : ∀ p ∈ e.primeFactors, (p : ℝ) ≤ w) (hv : |v| ≤ 1) :
    let q := extendTuple g e
    let U := extendTuple u b
    let N := markedTupleCount X (extendTuple q d) (extendTuple U b) a
    (if J ≤ e.primeFactors.card then N else 0) +
      |v * N - v * (markedTupleMain X q U a / d.totient)| ≤ loss X a b U J d q := by
  intro q U N
  have hq : Squarefree (univ.lcm q) := tuple_lcm_squarefree (by
    rintro (_|i) _
    · exact he
    · exact hg i)
  have heq : e ∣ univ.lcm q := dvd_lcm (mem_univ none)
  have hcard := card_le_card (Nat.primeFactors_mono heq hq.ne_zero)
  have hbnd := main_nonneg_le hx hl q U a
  have hφ : 0 < (d.totient : ℝ) := Nat.cast_pos.mpr
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd.ne_zero))
  have hqφ : 0 < ((univ.lcm q).totient : ℝ) := Nat.cast_pos.mpr
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq.ne_zero))
  have hX := zero_lt_two.trans_le hx
  have hext := mark_extra (X := X) (g := g) ha hb hab hu hub hd he hdp hep
  unfold loss
  rw [show X * (if J ≤ (univ.lcm q).primeFactors.card then (1:ℝ) / (univ.lcm q).totient
      else 0) / d.totient = if J ≤ (univ.lcm q).primeFactors.card then
        X / (univ.lcm q).totient / d.totient else 0 by split <;> ring]
  refine scalar_loss (div_nonneg hbnd.1 hφ.le) (div_le_div_of_nonneg_right hbnd.2 hφ.le)
    hv (fun h => h.trans hcard) ?_ ?_
  · rw [hext]
    change (if d.Coprime (univ.lcm q) then markedTupleMain X q U a / d.totient else 0) = _
    by_cases hc : d.Coprime (univ.lcm q)
    · simp [hc]
    have hn : X * (1 / ((d.totient : ℝ) * (univ.lcm q).totient)) ≠ 0 := by positivity
    rw [ite_eq_right hc,ite_eq_right hc,ite_eq_right hn]
  · by_cases hc : d.Coprime (univ.lcm q)
    · left; simp [hc]
    right
    rw [ite_eq_right hc]
    ring

end PrimeGapChains.ShiftModel
