import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The deterministic word inequality. Labels `i : Fin K` represent windows `i.val + 1`. -/

namespace PrimeGapChains

variable {K k : ℕ}

/-- A contiguous subword of `k + 1` pairwise distinct labels. -/
def HasChain (k : ℕ) (w : List (Fin K)) : Prop :=
  ∃ u v z, w = u ++ v ++ z ∧ v.length = k + 1 ∧ v.Nodup

def wordHeight (k : ℕ) (i : Fin K) : ℕ := min k (min (i.val + 1) (K - i.val))

theorem wordHeight_pos (hk : 0 < k) (i : Fin K) : 0 < wordHeight k i := by
  unfold wordHeight
  omega

/-- Occupancy at height one, factorial-moment score elsewhere. -/
noncomputable def wordScore (h r : ℕ) : ℝ :=
  if h = 1 then (if 0 < r then 1 else 0)
  else (r : ℝ) - (h : ℝ) / 2 * r * ((r : ℝ) - 1)

theorem word_count_sum (w : List (Fin K)) : ∑ i, w.count i = w.length := by
  simpa using Multiset.sum_count_eq_card (s := Finset.univ) (m := (w : Multiset (Fin K)))
    (fun i _ => Finset.mem_univ i)

private def charges (k : ℕ) (w : List (Fin K)) : ℕ :=
  ∑ i, wordHeight k i * (w.count i - 1)

private theorem charges_cons (k : ℕ) (i : Fin K) (w : List (Fin K)) :
    charges k (i :: w) = charges k w + (if i ∈ w then wordHeight k i else 0) := by
  have localCharge (j : Fin K) :
      wordHeight k j * ((i :: w).count j - 1) = wordHeight k j * (w.count j - 1) +
        (if i = j then (if i ∈ w then wordHeight k j else 0) else 0) := by
    by_cases heq : i = j
    · subst j
      rw [List.count_cons_self, Nat.add_sub_cancel, ite_eq_left rfl]
      by_cases hi : i ∈ w
      · rw [ite_eq_left hi, ← Nat.mul_succ, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (List.count_pos_iff.mpr hi)]
      · simp [hi, List.count_eq_zero_of_not_mem hi]
    · simp [heq, List.count_cons_of_ne heq]
  unfold charges
  simp_rw [localCharge]
  rw [Finset.sum_add_distrib, Fintype.sum_ite_eq]

/- For a bad word starting at `i`, keep a distinct prefix `p`. Its length controls the
right-hand charges. The extra allowance `k - i.val` controls the left-hand charges.
At a repeated label we restart the prefix, paying exactly one charge. -/
private theorem prefix_bound (hk : 0 < k) (i : Fin K) (w : List (Fin K))
    (hw : (i :: w).Pairwise (· ≤ ·)) (hbad : ¬ HasChain k (i :: w)) :
    ∃ p s, i :: w = p ++ s ∧ p.Nodup ∧ p.length ≤ k ∧ p.length ≤ K - i.val ∧
      (i :: w).length ≤ charges k (i :: w) + max p.length (k - i.val) := by
  induction w generalizing i with
  | nil =>
    refine ⟨[i], [], rfl, List.nodup_singleton _, hk, ?_, ?_⟩ <;>
      simp only [List.length_cons, List.length_nil] <;> omega
  | cons j w ih =>
    obtain ⟨hi, htail⟩ := List.pairwise_cons.mp hw
    have hij : i ≤ j := hi j (by simp)
    have hbad' : ¬ HasChain k (j :: w) := by
      rintro ⟨u, v, z, heq, hlen, hnd⟩
      exact hbad ⟨i :: u, v, z, congrArg (List.cons i) heq, hlen, hnd⟩
    obtain ⟨p, s, heq, hnd, hpk, hpK, hbound⟩ := ih j htail hbad'
    rcases hij.eq_or_lt with rfl | hlt
    · refine ⟨[i], i :: w, rfl, List.nodup_singleton _, hk, ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil]
        omega
      · rw [charges_cons, ite_eq_left (by simp), List.length_cons]
        change (i :: w).length + 1 ≤ charges k (i :: w) + wordHeight k i + max 1 (k - i.val)
        unfold wordHeight
        omega
    · have hnot : i ∉ j :: w := by
        intro hmem
        rcases List.mem_cons.mp hmem with h | h
        · exact hlt.ne h
        · exact hlt.not_ge ((List.pairwise_cons.mp htail).1 i h)
      have hnd' : (i :: p).Nodup := List.nodup_cons.mpr ⟨fun h =>
        hnot (heq.symm ▸ List.mem_append_left s h), hnd⟩
      have heq' : i :: j :: w = (i :: p) ++ s := congrArg (List.cons i) heq
      have hne : (i :: p).length ≠ k + 1 := fun h => hbad ⟨[], i :: p, s, heq', h, hnd'⟩
      refine ⟨i :: p, s, heq', hnd', ?_, ?_, ?_⟩
      · rw [List.length_cons] at hne ⊢
        omega
      · rw [List.length_cons]
        omega
      · rw [charges_cons, ite_eq_right hnot, List.length_cons, List.length_cons (as := p)]
        omega

open scoped Classical in
/-- Each occurrence after the first pays its height. This also covers empty words. -/
theorem word_repeat_le (hk : 0 < k) (w : List (Fin K)) (hw : w.Pairwise (· ≤ ·)) :
    (∑ i, ((w.count i : ℝ) - (wordHeight k i : ℝ) * ((w.count i - 1 : ℕ) : ℝ))) ≤
      (k : ℝ) + if HasChain k w then (w.length : ℝ) else 0 := by
  have hnat : w.length ≤ k + (if HasChain k w then w.length else 0) + charges k w := by
    split
    · omega
    next hbad =>
      cases w with
      | nil => simp
      | cons i w =>
        obtain ⟨p, _, _, _, hpk, _, hbound⟩ := prefix_bound hk i w hw hbad
        omega
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, word_count_sum, sub_le_iff_le_add]
  unfold charges at hnat
  exact_mod_cast hnat

theorem wordScore_le_repeat (h r : ℕ) :
    wordScore h r ≤ (r : ℝ) - (h : ℝ) * ((r - 1 : ℕ) : ℝ) := by
  cases r with
  | zero => simp [wordScore]
  | succ r =>
    simp only [wordScore, Nat.succ_pos, ↓reduceIte, Nat.cast_succ, Nat.succ_sub_one]
    split
    next heq => simp [heq]
    next =>
      have hsq : 0 ≤ (h : ℝ) * r * ((r : ℝ) - 1) := by
        cases r with
        | zero => simp
        | succ r =>
          rw [Nat.cast_succ, add_sub_cancel_right]
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast Nat.zero_le (r + 1)))
            (Nat.cast_nonneg _)
      linarith

open scoped Classical in
/-- Deterministic inequality for the score used in the finite weighted extraction. -/
theorem word_score_le (hk : 0 < k) (w : List (Fin K)) (hw : w.Pairwise (· ≤ ·)) :
    (∑ i, wordScore (wordHeight k i) (w.count i)) ≤
      (k : ℝ) + if HasChain k w then (w.length : ℝ) else 0 :=
  (Finset.sum_le_sum fun _ _ => wordScore_le_repeat _ _).trans (word_repeat_le hk w hw)

end PrimeGapChains
