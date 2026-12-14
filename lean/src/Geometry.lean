import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! From the union of fixed difference boxes to chains of actual prime gaps. -/

open Filter

noncomputable section

namespace PrimeGapChains

/-- Zero-based indexing, so `primeAt 0 = 2`. -/
def primeAt (n : ℕ) : ℝ := Nat.nth Nat.Prime n

def primeGap (n : ℕ) : ℝ := primeAt (n + 1) - primeAt n

def normalizedGap (n : ℕ) : ℝ := primeGap n / Real.log (primeAt n)

def InDyadic (k : ℕ) (X : ℝ) (n : ℕ) : Prop :=
  X < primeAt n ∧ primeAt (n + k) ≤ 2 * X

/-- The witness set counts each starting index at most once. -/
def ManyStarts (k : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∃ s : Finset ℕ,
    c * X / Real.log X ≤ s.card ∧ ∀ n ∈ s, InDyadic k X n ∧ P n

/-- The selected subsequence may vary with the starting index. -/
def InDifferenceBox {K : ℕ} (k : ℕ) (β : Fin K → ℝ) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ f : Fin (k + 1) → Fin K, StrictMono f ∧ ∀ j : ℕ, ∀ hj : j < k,
    |normalizedGap (n + j) - (β (f ⟨j + 1, by omega⟩) - β (f ⟨j, by omega⟩))| < ε

/-- Finite difference theorem at a fixed pair of dimensions `k, K`. -/
def DifferenceBoxes (k K : ℕ) : Prop :=
  ∀ β : Fin K → ℝ, Monotone β → ∀ ε : ℝ, 0 < ε → ManyStarts k (InDifferenceBox k β ε)

def LargeGaps (k : ℕ) (C D : ℝ) (n : ℕ) : Prop :=
  ∀ j : ℕ, j < k → C < normalizedGap (n + j) ∧ normalizedGap (n + j) < D

def RisingChain (k : ℕ) (C D A : ℝ) (n : ℕ) : Prop :=
  LargeGaps k C D n ∧ ∀ j : ℕ, j + 1 < k → A * primeGap (n + j) < primeGap (n + j + 1)

def FallingChain (k : ℕ) (C D A : ℝ) (n : ℕ) : Prop :=
  LargeGaps k C D n ∧ ∀ j : ℕ, j + 1 < k → A * primeGap (n + j + 1) < primeGap (n + j)

def chainBound (K : ℕ) (C A : ℝ) : ℝ := 4 * (C + 1) * (4 * (A + 1)) ^ (K - 1) + 2

variable {k K n : ℕ} {X C A : ℝ}

theorem primeAt_strictMono : StrictMono primeAt := by
  intro i j hij
  exact Nat.cast_lt.mpr (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime hij)

theorem InDyadic.bounds (hd : InDyadic k X n) {j : ℕ} (hj : j ≤ k) :
    X < primeAt (n + j) ∧ primeAt (n + j) ≤ 2 * X :=
  ⟨hd.1.trans_le (primeAt_strictMono.monotone (Nat.le_add_right n j)),
   (primeAt_strictMono.monotone (Nat.add_le_add_left hj n)).trans hd.2⟩

theorem ManyStarts.mono {P Q : ℕ → Prop} (h : ManyStarts k P)
    (hPQ : ∀ X : ℝ, 2 ≤ X → ∀ n, InDyadic k X n → P n → Q n) : ManyStarts k Q := by
  obtain ⟨c, hc, hs⟩ := h
  refine ⟨c, hc, (hs.and (eventually_ge_atTop 2)).mono ?_⟩
  rintro X ⟨⟨s, hcard, hall⟩, hX⟩
  refine ⟨s, hcard, ?_⟩
  intro n hn
  obtain ⟨hd, hp⟩ := hall n hn
  exact ⟨hd, hPQ X hX n hd hp⟩

/-- The same estimate works with either ordering of the two indices. -/
private theorem raw_ratio {i j : ℕ} (hX : 2 ≤ X) (hA : 1 < A)
    (hi : X < primeAt i ∧ primeAt i ≤ 2 * X) (hj : X < primeAt j ∧ primeAt j ≤ 2 * X)
    (hr : 2 * A * normalizedGap i < normalizedGap j) : A * primeGap i < primeGap j := by
  have hpi : 1 < primeAt i := by linarith [hi.1]
  have hpj : 1 < primeAt j := by linarith [hj.1]
  have hli := Real.log_pos hpi
  have hlj := Real.log_pos hpj
  have hlog : Real.log (primeAt i) ≤ 2 * Real.log (primeAt j) := by
    have h := Real.log_le_log (by linarith : 0 < primeAt i) hi.2
    rw [Real.log_mul (by norm_num) (by linarith : X ≠ 0)] at h
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (hX.trans hj.1.le),
      Real.log_le_log (by linarith : 0 < X) hj.1.le]
  have hgi : 0 < normalizedGap i :=
    div_pos (sub_pos.mpr (primeAt_strictMono (Nat.lt_succ_self i))) hli
  have hAi := mul_pos (by linarith : 0 < A) hgi
  have hcancel (m : ℕ) (hm : 0 < Real.log (primeAt m)) :
      normalizedGap m * Real.log (primeAt m) = primeGap m := div_mul_cancel₀ _ hm.ne'
  calc
    A * primeGap i = A * normalizedGap i * Real.log (primeAt i) := by
      rw [mul_assoc, hcancel i hli]
    _ ≤ A * normalizedGap i * (2 * Real.log (primeAt j)) := mul_le_mul_of_nonneg_left hlog hAi.le
    _ = 2 * A * normalizedGap i * Real.log (primeAt j) := by ring
    _ < normalizedGap j * Real.log (primeAt j) := mul_lt_mul_of_pos_right hr hlj
    _ = primeGap j := hcancel j hlj

/- Translating all nodes has no effect on the union of boxes. -/
private def node (C A : ℝ) (i : Fin K) := 4 * (C + 1) * (4 * (A + 1)) ^ i.val

private theorem node_mono (hC : 0 < C) (hA : 1 < A) : Monotone (node (K := K) C A) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ 4 * (A + 1))
    (show i.val ≤ j.val from hij)) (by linarith)

private theorem node_lower (i : Fin K) (hC : 0 < C) (hA : 1 < A) :
    4 * (C + 1) ≤ node C A i := by
  exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))

private theorem node_step {i j : Fin K} (hC : 0 < C) (hA : 1 < A) (hij : i < j) :
    node C A i * (4 * (A + 1)) ≤ node C A j := by
  unfold node
  rw [mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ 4 * (A + 1))
    (show i.val + 1 ≤ j.val from hij)) (by linarith)

private theorem node_bounds {i j : Fin K} {x : ℝ} (hC : 0 < C) (hA : 1 < A)
    (hij : i < j) (hx : |x - (node C A j - node C A i)| < 1) :
    C < x ∧ x < chainBound K C A := by
  have hi := node_lower i hC hA
  have hj : node C A j ≤ 4 * (C + 1) * (4 * (A + 1)) ^ (K - 1) := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ 4 * (A + 1))
      (show j.val ≤ K - 1 by omega)) (by linarith)
  obtain ⟨hxl, hxu⟩ := abs_lt.mp hx
  constructor
  · linarith [node_step hC hA hij, mul_pos (by linarith : 0 < node C A i) (sub_pos.mpr hA)]
  · unfold chainBound
    linarith

private theorem node_ratio {i j l : Fin K} {x y : ℝ} (hC : 0 < C) (hA : 1 < A)
    (hjl : j < l) (hx : |x - (node C A j - node C A i)| < 1)
    (hy : |y - (node C A l - node C A j)| < 1) : 2 * A * x < y := by
  have hi := node_lower i hC hA
  have hj := node_lower j hC hA
  have hxj : x < node C A j := by linarith [(abs_lt.mp hx).2]
  have hAj := mul_pos (by linarith : 0 < A) (by linarith : 0 < node C A j)
  linarith [(abs_lt.mp hy).1, node_step hC hA hjl,
    mul_lt_mul_of_pos_left hxj (by linarith : 0 < A)]

/-- Both directions use accuracy one, the same upper bound, and separate counting constants. -/
theorem chains_of_differenceBoxes (h : DifferenceBoxes k K) (hC : 0 < C) (hA : 1 < A) :
    C < chainBound K C A ∧
    ManyStarts k (RisingChain k C (chainBound K C A) A) ∧
    ManyStarts k (FallingChain k C (chainBound K C A) A) := by
  have hm : Monotone (node (K := K) C A) := node_mono hC hA
  refine ⟨?_, ?_, ?_⟩
  · have hpow : 1 ≤ (4 * (A + 1)) ^ (K - 1) := one_le_pow₀ (by linarith)
    unfold chainBound
    linarith [le_mul_of_one_le_right (by linarith : 0 ≤ 4 * (C + 1)) hpow]
  · apply (h _ hm 1 zero_lt_one).mono
    rintro X hX n hd ⟨f, hf, hbox⟩
    constructor
    · intro j hj
      apply node_bounds hC hA _ (hbox j hj)
      exact hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    · intro j hj
      apply raw_ratio hX hA (hd.bounds (show j ≤ k by omega)) (hd.bounds hj.le)
      apply node_ratio hC hA _ (hbox j (by omega)) (hbox (j + 1) hj)
      exact hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (j + 1)))
  · have href : Monotone (fun i : Fin K => -node C A i.rev) :=
      fun _ _ hij => neg_le_neg (hm (Fin.rev_anti hij))
    apply (h _ href 1 zero_lt_one).mono
    rintro X hX n hd ⟨f, hf, hbox⟩
    simp only [neg_sub_neg] at hbox
    constructor
    · intro j hj
      apply node_bounds hC hA _ (hbox j hj)
      exact Fin.rev_strictAnti (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j)))
    · intro j hj
      apply raw_ratio hX hA (hd.bounds hj.le) (hd.bounds (show j ≤ k by omega))
      apply node_ratio hC hA _ (hbox (j + 1) hj) (hbox j (by omega))
      exact Fin.rev_strictAnti (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j)))

end PrimeGapChains

end
