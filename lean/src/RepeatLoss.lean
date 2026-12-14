import IntervalMean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.PrimeCounting

/-! Removing repeated tuples from the average of the truncated singular series. -/

open Finset Filter Real
open scoped Classical Topology
noncomputable section

namespace PrimeGapChains

variable {s : ℕ} {S : Fin s → Finset ℕ} {c L : ℝ}

private theorem diagonal_card (S : Fin s → Finset ℕ) (i j : Fin s) :
    #{a ∈ Fintype.piFinset S | i ≠ j ∧ a i = a j} * (S i).card ≤
      (Fintype.piFinset S).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun v => Function.update v.1 i v.2)
  · intro v hv
    obtain ⟨ha, hx⟩ := mem_product.mp hv
    have h := Fintype.mem_piFinset.mp (mem_filter.mp ha).1
    apply Fintype.mem_piFinset.mpr
    intro k
    by_cases hk : k = i
    · simpa [hk] using hx
    · simpa [hk] using h k
  · intro v hv w hw he
    obtain ⟨hij, hv'⟩ := (mem_filter.mp (mem_product.mp hv).1).2
    have hw' := (mem_filter.mp (mem_product.mp hw).1).2.2
    have hother (k : Fin s) (hk : k ≠ i) : v.1 k = w.1 k := by simpa [hk] using congrFun he k
    apply Prod.ext
    · funext k
      by_cases hk : k = i
      · exact hk ▸ hv'.trans ((hother j hij.symm).trans hw'.symm)
      · exact hother k hk
    · simpa using congrFun he i

theorem repeated_card_bound (hS : ∀ i, L * c ≤ ((S i).card : ℝ)) (hLc : 0 ≤ L * c) :
    (#{a ∈ Fintype.piFinset S | ¬Function.Injective a} : ℝ) * (L * c) ≤
      (s : ℝ) ^ 2 * ∏ i, ((S i).card : ℝ) := by
  let D := fun ij : Fin s × Fin s =>
    (Fintype.piFinset S).filter (fun a => ij.1 ≠ ij.2 ∧ a ij.1 = a ij.2)
  have hsub : (Fintype.piFinset S).filter (fun a => ¬Function.Injective a) ⊆ univ.biUnion D := by
    intro a ha
    obtain ⟨ha, hn⟩ := mem_filter.mp ha
    simp only [Function.Injective, not_forall] at hn
    obtain ⟨i, j, he, hne⟩ := hn
    exact mem_biUnion.mpr ⟨(i,j), mem_univ _, mem_filter.mpr ⟨ha, hne, he⟩⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hLc).trans ?_
  rw [Nat.cast_sum, sum_mul]
  have hb : ∀ ij : Fin s × Fin s,
      ((D ij).card : ℝ) * (L * c) ≤ ((Fintype.piFinset S).card : ℝ) := by
    intro ij
    refine (mul_le_mul_of_nonneg_left (hS ij.1) (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast diagonal_card S ij.1 ij.2
  simpa only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_piFinset, Nat.cast_prod, Nat.cast_mul, sq] using
    sum_le_sum (s := univ) (fun ij _ => hb ij)

private theorem consecutive_product {n : ℕ} (hn : 1 ≤ n) :
    (∏ k ∈ Icc 2 n, (1 - 1 / (k : ℝ))⁻¹) = (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega), ih, Nat.cast_succ]
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show 1 - 1 / ((n : ℝ) + 1) = n / ((n : ℝ) + 1) by field_simp; ring]
    field_simp

theorem shiftSingular_le_pow {n : ℕ} (hn : 1 ≤ n) (a : Fin s → ℕ) :
    shiftSingular (Nat.primesLE n) (fun _ hp => Nat.prime_of_mem_primesLE hp) a ≤ (n : ℝ) ^ s := by
  have hpos (p : ℕ) (hp : 2 ≤ p) : 0 < 1 - 1 / (p : ℝ) := by
    have h : (1 : ℝ) < p := by exact_mod_cast hp
    exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans h)).mpr h)
  have hsub : Nat.primesLE n ⊆ Icc 2 n := fun _ hp =>
    mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE hp, Nat.le_of_mem_primesLE hp⟩
  have hprod : (∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ))⁻¹) ≤ (n : ℝ) := by
    refine le_trans ?_ (consecutive_product hn).le
    apply prod_le_prod_of_subset_of_one_le₀ hsub
    · exact fun p hp => (inv_pos.mpr (hpos p (Nat.two_le_of_mem_primesLE hp))).le
    · intro p hp _
      exact (one_le_inv₀ (hpos p (mem_Icc.mp hp).1)).mpr (sub_le_self _ (by positivity))
  rw [shiftSingular_eq]
  refine le_trans ?_ (pow_le_pow_left₀ (prod_nonneg fun p hp =>
    (inv_pos.mpr (hpos p (Nat.two_le_of_mem_primesLE hp))).le) hprod s)
  rw [← prod_pow]
  apply prod_le_prod₀
  · intro p hp
    have hp' := (Nat.prime_of_mem_primesLE hp).pos
    have hcard : (univ.image (fun i => a i % p)).card ≤ p := by
      refine (card_le_card (t := range p) ?_).trans_eq (card_range p)
      exact image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ hp')
    exact div_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hcard)))
      (pow_nonneg (hpos p (Nat.two_le_of_mem_primesLE hp)).le _)
  · intro p hp
    rw [inv_pow, ← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity))
      (pow_nonneg (hpos p (Nat.two_le_of_mem_primesLE hp)).le _)

def repeatLoss (S : Fin s → Finset ℕ) (L : ℝ) : ℝ :=
  (∑ a ∈ Fintype.piFinset S with ¬Function.Injective a,
    shiftSingular (Nat.primesLE ⌊log L / 4⌋₊) (fun _ hp => Nat.prime_of_mem_primesLE hp) a) /
      (∏ i, ((S i).card : ℝ))

theorem repeatLoss_nonneg (S : Fin s → Finset ℕ) (L : ℝ) : 0 ≤ repeatLoss S L := by
  unfold repeatLoss
  apply div_nonneg _ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  exact sum_nonneg fun _ _ => truncatedSingular_nonneg (fun _ hp => Nat.prime_of_mem_primesLE hp) _

theorem repeatLoss_le (hc : 0 < c) (hL : 0 < L) (hlog : 4 ≤ log L)
    (hS : ∀ i, L * c ≤ ((S i).card : ℝ)) :
    repeatLoss S L ≤ (s : ℝ) ^ 2 / c * (log L ^ s / L) := by
  have hLc := mul_pos hL hc
  have hprod : 0 < ∏ i, ((S i).card : ℝ) := prod_pos fun i _ => hLc.trans_le (hS i)
  have hn : 1 ≤ ⌊log L / 4⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hl : (⌊log L / 4⌋₊ : ℝ) ≤ log L :=
    (Nat.floor_le (by linarith : 0 ≤ log L / 4)).trans (by linarith)
  have hb := (le_div_iff₀ hLc).mpr (repeated_card_bound hS hLc.le)
  unfold repeatLoss
  rw [div_le_iff₀ hprod]
  refine (sum_le_sum fun a _ => (shiftSingular_le_pow hn a).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hl s)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hb (pow_nonneg (by linarith : 0 ≤ log L) s)).trans_eq ?_
  ring

theorem tendsto_repeatLoss {α : Type*} {l : Filter α} {scale : α → ℝ}
    {S : α → Fin s → Finset ℕ} (hc : 0 < c) (hscale : Tendsto scale l atTop)
    (hS : ∀ᶠ x in l, ∀ i, scale x * c ≤ ((S x i).card : ℝ)) :
    Tendsto (fun x => repeatLoss (S x) (scale x)) l (𝓝 0) := by
  have hlog : Tendsto (fun L : ℝ => log L ^ s / L) atTop (𝓝 0) := by
    simpa only [rpow_natCast, rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (s : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have hb : Tendsto (fun x => (s : ℝ) ^ 2 / c * (log (scale x) ^ s / scale x)) l (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using (hlog.comp hscale).const_mul ((s : ℝ) ^ 2 / c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · exact Eventually.of_forall fun _ => repeatLoss_nonneg _ _
  filter_upwards [hscale.eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp hscale).eventually (eventually_ge_atTop 4), hS] with x hx hl hs
  exact repeatLoss_le hc hx hl hs

end PrimeGapChains

end
