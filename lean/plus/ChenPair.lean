import ChenPairPoint
import ChenSums
import TripleBound

open Finset Filter Real
open scoped Topology
noncomputable section
namespace PrimeGapChains

private def chenMain : ℝ :=
  2 / 3.1 * (1 + 0.1 ^ 2 / 4 - 3 * 0.1 ^ 3 / 20) - 0.1 ^ 2 * 0.9 / 4

theorem chen_pair_numerical :
    (2 / 3.1 * (1 + 0.1 ^ 2 / 4 - 3 * 0.1 ^ 3 / 20) - 0.1 ^ 2 * 0.9 / 4) / 0.16129 +
      (46 : ℝ) * 0.096 ^ 3 / 6 / 2 < 3.9989 := by
  norm_num

private theorem chen_pair_margin {M Z η : ℝ} (hM : 0 ≤ M) (hZ : 0 < Z) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ((exp (-eulerMascheroniConstant) / 0.16129 * M + δ) *
        (exp eulerMascheroniConstant * chenMain + δ) + 2 * δ +
        (46 * 0.096 ^ 3 / 6 * M + δ) / 2) / Z ≤ 3.9989 * M / Z + η := by
  let f (δ : ℝ) := ((exp (-eulerMascheroniConstant) / 0.16129 * M + δ) *
      (exp eulerMascheroniConstant * chenMain + δ) + 2 * δ +
      (46 * 0.096 ^ 3 / 6 * M + δ) / 2) / Z
  have h0 : f 0 = (chenMain / 0.16129 + 46 * 0.096 ^ 3 / 6 / 2) * M / Z := by
    have he := Real.exp_pos eulerMascheroniConstant
    unfold f
    rw [exp_neg]
    field_simp
    ring
  have hlt : f 0 < 3.9989 * M / Z + η := by
    rw [h0]
    exact lt_add_of_le_of_pos (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right chen_pair_numerical.le hM) hZ.le) hη
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (show Continuous f by unfold f; fun_prop).continuousWithinAt
  exact (eventually_mem_nhdsWithin.and (ht.eventually (ge_mem_nhds hlt))).exists

theorem sharpPair_of_chen (h : ChenPairInput) : SharpPairBound := by
  intro κ _ _ ξ Λ ε B hB t hs k η hη
  obtain ⟨C,hC,hinput⟩ := h hB t hs k
  obtain ⟨T⟩ := exists_tripleSieve
  let c := (deleteCoeff (t.T k))^[2] (powerCoeff t.d t.a)
  let M := ξ k ^ 2 * coeffMass t.w t.d c
  have hM : 0 ≤ M := by
    refine mul_nonneg (sq_nonneg _) (sum_nonneg fun n _ =>
      mul_nonneg (sq_nonneg _) (boxMass_nonneg ?_ n))
    intro i
    exact (mul_pos (hB.pos i.1) (t.regional.energy_pos i)).le
  have hZ : 0 < t.Z := t.Z_pos
  obtain ⟨δ,hδ,hmargin⟩ := chen_pair_margin hM hZ hη
  have h3 := T.restrictedSquare_bound (color := Prod.fst) hB t.tensor t.regional.b_pos
    t.regional.disjoint hs c k hδ
  filter_upwards [eventually_gt_atTop 1,hB.disjoint,hinput δ hδ,
    ChenSums.levels C hC,chen_score_bound (Ω := PairPoint) C hC hδ,h3]
    with X hX hdis hi hl h2 ht
  let w := log X ^ C
  let W := pairWeight Prod.fst (B X) t.G t.d c w X
  let A := pairMass Prod.fst (B X) t.G t.d c k w X
  have hw : w ≤ X := hl.2.1.le.trans (rpow_le_self_of_one_le hX.le (by norm_num))
  have hW (x : PairPoint) (_ : x ∈ pairSample X (B X k)) : 0 ≤ W x :=
    pairWeight_nonneg _ _ _ _ _ _ (zero_lt_one.trans hX) x
  have hA : 0 ≤ A := sum_nonneg hW
  have hscore := h2 (pairSample X (B X k)) pairValue W A hW hA hi.1
  have hc : 0 ≤ exp eulerMascheroniConstant * chenMain + δ :=
    add_nonneg (mul_nonneg (exp_pos _).le (by norm_num [chenMain])) hδ.le
  have hu := hscore.trans (add_le_add_left (mul_le_mul_of_nonneg_right hi.2 hc) _)
  have ht' : dyadicMean X (T.restrictedSquare Prod.fst (B X) t.G t.d c k X) ≤
      46 * 0.096 ^ 3 / 6 * M + δ := by
    unfold M
    rw [mul_comm (ξ k ^ 2)]
    exact ht
  have hpoint := chen_pair_mean_le hB t T k hX hw hdis
  rw [mul_assoc (3.9989 : ℝ)]
  exact hpoint.trans ((div_le_div_of_nonneg_right
    (add_le_add hu (div_le_div_of_nonneg_right ht' (by norm_num : (0 : ℝ) ≤ 2)))
    hZ.le).trans hmargin)

end PrimeGapChains
