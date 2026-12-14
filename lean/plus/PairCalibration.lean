import SelbergChannel
import SelbergLimit
import ChenPairInput

open Filter Finset Real Function
open scoped Topology ContDiff Classical
noncomputable section
namespace PrimeGapChains
open SlotPattern

def PairDistribution : Prop :=
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {ξ Λ : κ → ℝ} {ε : ℝ}
    {B : ℝ → κ → Finset ℕ}, Regions B ξ → ∀ t : Tuned ξ Λ ε,
    2 * (∑ i, (t.d i : ℝ) * t.b i) < 0.0000005 →
    ∀ (k : κ) (c : (κ × Fin t.N → ℕ) → ℝ),
    ∃ C : ℕ, 2 ≤ C ∧ ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop,
      let w := log X ^ C
      chenResidual w X (pairSample X (B X k)) pairValue
        (pairWeight Prod.fst (B X) t.G t.d c w X)
        (pairMass Prod.fst (B X) t.G t.d c k w X) ≤ η

private theorem choose_calibration (T : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ (sieveConstant + δ) * ((10 + δ) * T + 2 * δ) ≤
      exp (-eulerMascheroniConstant) / 0.16129 * T + η := by
  let f (δ : ℝ) := (sieveConstant + δ) * ((10 + δ) * T + 2 * δ)
  have h : Continuous f := by unfold f; fun_prop
  have h0 : f 0 = exp (-eulerMascheroniConstant) / 0.16129 * T := by
    unfold f sieveConstant
    ring
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := h.continuousWithinAt
  rw [h0] at hlim
  exact (eventually_mem_nhdsWithin.and
    (hlim.eventually (ge_mem_nhds (lt_add_of_pos_right _ hη)))).exists

theorem chen_input_of_distribution (hDist : PairDistribution) : ChenPairInput := by
  intro κ _ _ ξ Λ ε B hB t hb k
  let c := (deleteCoeff (t.T k))^[2] (powerCoeff t.d t.a)
  let T := ξ k ^ 2 * coeffMass t.w t.d c
  have hT : 0 ≤ T := by
    have hw : ∀ i, 0 ≤ t.w i := fun i =>
      mul_nonneg (hB.pos i.1).le (t.regional.energy_pos i).le
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (boxMass_nonneg hw _))
  obtain ⟨C,hC,hres⟩ := hDist hB t hb k c
  refine ⟨C,hC,fun η hη => ?_⟩
  obtain ⟨δ,hδ,hend⟩ := choose_calibration T hη
  obtain ⟨F,hc,hf,h₀,hv,hd,_,henergy⟩ :=
    exists_smooth_channel (a := 0) le_rfl (by norm_num : (0 : ℝ) < 0.1) hδ
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hf.continuous
  have hE : energy F < 10 + δ := by
    unfold energy
    convert henergy using 1
    norm_num
  have hs : 2 * (∑ i, (t.d i : ℝ) * t.b i) + 2 * Fintype.card Unit * 0.1 < 1/2 := by
    simp only [Fintype.card_unit, Nat.cast_one]
    linarith
  have hlim := tendsto_markedSquare hB (fun _ : Bool => k) (fun _ : Unit => true) (some false)
    (fun {_ _} _ => Subsingleton.elim _ _) (by
      rintro (_|_)
      · exact .inr rfl
      · exact .inl ⟨(),rfl⟩)
    (by intro a ha; obtain rfl : false = a := Option.mem_some_iff.mp ha; simp)
    t.tensor t.regional.b_pos t.regional.disjoint hf hc hv (hd 0 le_rfl (.inl le_rfl)) hs c
  have hmain : coeffMass (fun i => ξ i.1 * energy (t.G i)) t.d c *
      extraMoment Unit (fun _ : Bool => k) ξ F = energy F * T := by
    have h : extraMoment Unit (fun _ : Bool => k) ξ F = energy F * ξ k ^ 2 := by
      simp [extraMoment,mul_comm]
    rw [h]
    change coeffMass t.w t.d c * _ = _
    unfold T
    ring
  rw [hmain] at hlim
  have hth : energy F * T < (10 + δ) * T + δ :=
    lt_add_of_le_of_pos (mul_le_mul_of_nonneg_right hE.le hT) hδ
  filter_upwards [eventually_gt_atTop 1, eventually_logpow_ge C hC,
    short_sift_bound C hC hδ, hlim.eventually (ge_mem_nhds hth), hres η hη,
    hres (δ / (M ^ 2 + 1)) (by positivity)] with X hx hw hsift hmean hη' hr
  refine ⟨hη',?_⟩
  let w := log X ^ C
  let W := pairWeight Prod.fst (B X) t.G t.d c w X
  let S := pairSample X (B X k)
  let A := pairMass Prod.fst (B X) t.G t.d c k w X
  have hA : 0 ≤ A := sum_nonneg fun x _ =>
    pairWeight_nonneg _ _ _ _ _ _ (zero_lt_one.trans hx) x
  have hw' : 2 ≤ w := le_trans (by norm_num) hw
  have hBnd := chen_selberg_transfer hw' hx hA S pairValue W (sieveChannel F X)
    (sieveChannel_one h₀ X) (sieveChannel_support hx hv)
    (sieveChannel_bound (M := M) (fun x => hM x) X)
  have hev := (pair_channel_bound Prod.fst (B X) t.G t.d c k (w := w) hx hv).trans hmean
  have hre : M ^ 2 * chenResidual w X S pairValue W A ≤ δ := by
    refine (mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  have hsel := shortSelbergMass_pos (phiSieve hw' (X ^ (0.16129 : ℝ)))
    (one_le_rpow hx.le (by norm_num : (0 : ℝ) ≤ 0.1))
  have hA' := hBnd.trans (mul_le_mul_of_nonneg_left (add_le_add hev hre) hsel.le)
  refine (mul_le_mul_of_nonneg_right hA' (siftEuler_pos hw' _).le).trans ?_
  rw [mul_right_comm, add_assoc, ← two_mul]
  exact (mul_le_mul_of_nonneg_right (hsift hw') (by positivity)).trans hend

end PrimeGapChains
