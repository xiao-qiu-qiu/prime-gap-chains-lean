import ChenPairInput
import TripleBand

open Finset Function Real
open scoped Classical
noncomputable section
namespace PrimeGapChains

private theorem choose_three_offset (n : ℕ) : n ≤ 2 + n.choose 3 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 2 ≤ n
    · have hp := Nat.choose_pos h
      rw [Nat.choose_succ_succ n 2]
      change n + 1 ≤ 2 + (n.choose 2 + n.choose 3)
      omega
    · omega

theorem chen_score_compensated {w X : ℝ} {m : ℕ} (hm : m ≠ 0) :
    0 ≤ chenScore w X m + tripleCount X m / 2 := by
  let P := (chenBand X).filter (· ∣ m)
  have hs : P.powersetCard 3 ⊆ (triples X).filter (fun S => (∏ p ∈ S, p) ∣ m) := by
    intro S hS
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs.trans (filter_subset _ _),hc⟩,?_⟩
    refine (prod_dvd_prod_of_subset S m.primeFactors (fun p => p) ?_).trans
      (Nat.prod_primeFactors_dvd m)
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp (hs hp)
    exact Nat.mem_primeFactors.mpr ⟨(mem_chenBand.mp hp).1,hd,hm⟩
  have hc := card_le_card hs
  rw [card_powersetCard] at hc
  have hh : (P.card : ℝ) ≤ 2 + tripleCount X m := by
    unfold tripleCount
    exact_mod_cast (choose_three_offset P.card).trans (Nat.add_le_add_left hc 2)
  rw [chenScore]
  split
  · unfold P at hh
    linarith
  · unfold tripleCount
    positivity

private theorem large_prime_factor {X : ℝ} {m p : ℕ} (hm : X < m)
    (hp : m.Prime) (h : p ∈ m.primeFactors) : X < p := by
  have e := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors h) hp).mp
    (Nat.dvd_of_mem_primeFactors h)
  exact e.symm ▸ hm

private theorem chen_score_prime {X w : ℝ} {m : ℕ} (hX : 1 < X) (hm : X < m)
    (hp : m.Prime) : chenScore w X m = 1 := by
  have hsmall (p : ℕ) (h : p.Prime) (hl : (p : ℝ) < X ^ (0.177419 : ℝ)) : ¬p ∣ m := by
    intro hd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq h hp).mp hd
    exact hm.not_ge (hl.le.trans (rpow_le_self_of_one_le hX.le (by norm_num)))
  have hc : m.Coprime (siftModulus w (X ^ (0.16129 : ℝ))) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    obtain ⟨hp,_,hl⟩ := mem_siftPrimes.mp h
    exact (hp.coprime_iff_not_dvd.mpr
      (hsmall p hp (hl.trans (rpow_lt_rpow_of_exponent_lt hX (by norm_num))))).symm
  have he : (chenBand X).filter (· ∣ m) = ∅ :=
    filter_eq_empty_iff.mpr fun p h => hsmall p (mem_chenBand.mp h).1 (mem_chenBand.mp h).2.2
  simp [chenScore,hc,he]

variable {J κ : Type*} [Fintype J] [DecidableEq J]
    {B : κ → Finset ℕ} {G : J → ℝ → ℝ} {d : J → ℕ} {c : (J → ℕ) → ℝ}
    {X w : ℝ} {z : ℕ}

private def correctionTerm (T : TripleSieve) (color : J → κ) (B : κ → Finset ℕ)
    (G : J → ℝ → ℝ) (d : J → ℕ) (c : (J → ℕ) → ℝ) (w X : ℝ) (z : ℕ) (v : Bool → ℕ) : ℝ :=
  pairWeight color B G d c w X (z,v) * chenScore w X (z + v true) +
    (1 / X) * (T.sieveSum X z (v false) (v true) ^ 2 *
      slotWeight color (fun j => B j \ univ.image v) G d c X z ^ 2 * tripleCount X (z + v true)) / 2

private theorem correction_nonneg (T : TripleSieve) (color : J → κ)
    (hX : 1 < X) (hz : X < z) (v : Bool → ℕ) :
    0 ≤ correctionTerm T color B G d c w X z v := by
  have hx := zero_lt_one.trans hX
  have hz' : 0 < z := Nat.cast_pos.mp (hx.trans hz)
  have hA : X < ((z + v false : ℕ) : ℝ) :=
    hz.trans_le (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have hB : z + v true ≠ 0 := by omega
  unfold correctionTerm pairWeight pairValue primeMark
  dsimp only
  have hc : 0 ≤ tripleCount X (z + v true) := Nat.cast_nonneg _
  split
  next hpre =>
    split
    next ha =>
      by_cases hcop : (z + v true).Coprime (siftModulus w (X ^ (0.16129 : ℝ)))
      · have ha' (p : ℕ) (hp : p ∈ (z + v false).primeFactors) :
            X ^ (0.16129 : ℝ) ≤ (p : ℝ) :=
          (rpow_le_self_of_one_le hX.le (by norm_num)).trans (large_prime_factor hA ha hp).le
        have hb' (p : ℕ) (hp : p ∈ (z + v true).primeFactors) :
            X ^ (0.16129 : ℝ) ≤ (p : ℝ) := by
          by_contra! h
          have hprime := Nat.prime_of_mem_primeFactors hp
          have hs : p ∈ siftPrimes w (X ^ (0.16129 : ℝ)) :=
            mem_siftPrimes.mpr ⟨hprime,hpre p hp,h⟩
          have he := Nat.coprime_prod_right_iff.mp hcop p hs
          exact hprime.coprime_iff_not_dvd.mp he.symm (Nat.dvd_of_mem_primeFactors hp)
        rw [T.sieveSum_eq_one hX hz' ha' hb']
        have h := chen_score_compensated (w := w) (X := X) hB
        convert mul_nonneg (mul_nonneg (one_div_nonneg.mpr hx.le)
          (sq_nonneg (slotWeight color (fun j => B j \ univ.image v) G d c X z))) h using 1
        ring
      · rw [chenScore,ite_eq_right hcop,mul_zero,zero_add]
        positivity
    · rw [zero_mul,mul_zero,zero_mul,zero_add]
      positivity
  · rw [zero_mul,zero_add]
    positivity

private theorem correction_lower (T : TripleSieve) (color : J → κ)
    (hX : 1 < X) (hw : w ≤ X) (hz : X < z) (v : Bool → ℕ)
    (ha : (z + v false).Prime) (hb : (z + v true).Prime) :
    (1 / X) * slotWeight color (fun j => B j \ univ.image v) G d c X z ^ 2 ≤
      correctionTerm T color B G d c w X z v := by
  have hB : X < ((z + v true : ℕ) : ℝ) :=
    hz.trans_le (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have hpre : preSieved w (z + v true) := fun _ hp =>
    hw.trans_lt (large_prime_factor hB hb hp)
  unfold correctionTerm
  rw [chen_score_prime hX hB hb,mul_one]
  have he : pairWeight color B G d c w X (z,v) =
      (1 / X) * slotWeight color (fun j => B j \ univ.image v) G d c X z ^ 2 := by
    simp [pairWeight,pairValue,hpre,primeMark,ha]
  rw [he]
  have := zero_lt_one.trans hX
  apply le_add_of_nonneg_right
  unfold tripleCount
  positivity

private theorem chen_pair_row [DecidableEq κ] (T : TripleSieve) (color : J → κ) (k : κ)
    (hB : Pairwise (fun j k => Disjoint (B j) (B k))) (hX : 1 < X) (hw : w ≤ X) (hz : X < z)
    (h₀ : ∀ j, G j 0 = 1) (hG : ∀ j t, 1 ≤ t → G j t = 0)
    (hc : ∀ r ∉ degreeBox d, c r = 0) :
    1 / X * (slotWeight color B G d c X z ^ 2 * regionCount B k z *
        ((regionCount B k z : ℝ) - 1)) ≤
      ∑ v ∈ Fintype.piFinset (fun _ : Bool => B k) with Injective v,
        correctionTerm T color B G d ((deleteCoeff (univ.filter fun j => color j = k))^[2] c)
          w X z v := by
  let U := (B k).filter (fun a => (z + a).Prime)
  let pair (p : ℕ × ℕ) (t : Bool) := cond t p.2 p.1
  have hinj : Injective pair := fun _ _ h => Prod.ext (congrFun h false) (congrFun h true)
  calc
    _ = ∑ _ ∈ U.offDiag, (1 / X) * slotWeight color B G d c X z ^ 2 := by
      have hle : U.card ≤ U.card * U.card := by
        by_cases h : U.card = 0
        · simp [h]
        exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
      rw [sum_const,nsmul_eq_mul,offDiag_card,Nat.cast_sub hle,Nat.cast_mul]
      change 1 / X * (_ * (U.card : ℝ) * ((U.card : ℝ) - 1)) = _
      ring
    _ ≤ _ := by
      refine sum_le_sum_of_injOn pair hinj.injOn ?_ ?_ ?_
      · rintro v hv
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
        obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp hp
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,?_⟩
        · rintro (_|_)
          · exact (mem_filter.mp ha).1
          · exact (mem_filter.mp hb).1
        · intro i j
          cases i <;> cases j <;> simp [pair,hab,hab.symm]
      · rintro ⟨a,b⟩ hp
        obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp hp
        obtain ⟨ha,hpa⟩ := mem_filter.mp ha
        obtain ⟨hb,hpb⟩ := mem_filter.mp hb
        have him (j : κ) : B j \ univ.image (pair (a,b)) = ((B j).erase a).erase b := by
          ext x
          simp [pair]
          grind
        rw [slotWeight_erase_two color hB ha hb hab hX hz hpa hpb h₀ hG hc]
        simpa only [him] using correction_lower (B := B) (G := G) (d := d)
          (c := (deleteCoeff (univ.filter fun j => color j = k))^[2] c)
          T color hX hw hz (pair (a,b)) hpa hpb
      · exact fun v _ _ => correction_nonneg T color hX hz v

theorem chen_pair_mean_le [Fintype κ] [DecidableEq κ] {ξ Λ : κ → ℝ} {ε : ℝ}
    {B : ℝ → κ → Finset ℕ} (hB : Regions B ξ) (t : Tuned ξ Λ ε)
    (T : TripleSieve) (k : κ) (hX : 1 < X) (hw : w ≤ X)
    (hd : Pairwise (fun j k => Disjoint (B X j) (B X k))) :
    let c := (deleteCoeff (t.T k))^[2] (powerCoeff t.d t.a)
    dyadicMean X (fun n => t.weight B X n * regionCount (B X) k n *
      ((regionCount (B X) k n : ℝ) - 1)) ≤
      ((∑ x ∈ pairSample X (B X k), pairWeight Prod.fst (B X) t.G t.d c w X x *
        chenScore w X (pairValue x)) +
        dyadicMean X (T.restrictedSquare Prod.fst (B X) t.G t.d c k X) / 2) / t.Z := by
  intro c
  have hc : ∀ r ∉ degreeBox t.d, powerCoeff t.d t.a r = 0 := fun _ h => ite_eq_right h
  let W := correctionTerm T Prod.fst (B X) t.G t.d c w X
  have he :
      (∑ x ∈ pairSample X (B X k), pairWeight Prod.fst (B X) t.G t.d c w X x *
        chenScore w X (pairValue x)) +
        dyadicMean X (T.restrictedSquare Prod.fst (B X) t.G t.d c k X) / 2 =
      ∑ z ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        ∑ v ∈ Fintype.piFinset (fun _ : Bool => B X k) with Injective v, W z v := by
    unfold pairSample dyadicMean TripleSieve.restrictedSquare W correctionTerm pairValue
    rw [sum_product]
    simp only [sum_add_distrib,← sum_div,← mul_sum]
  rw [he,dyadicMean,mul_sum,sum_div]
  refine sum_le_sum fun z hz => ?_
  have hz' := (Nat.floor_lt (zero_lt_one.trans hX).le).mp (mem_Ioc.mp hz).1
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (chen_pair_row T Prod.fst k hd hX hw hz' t.regional.at_zero (t.channels_small hB) hc)
    (show 0 ≤ t.Z from t.Z_pos.le))
  unfold Tuned.weight
  ring

end PrimeGapChains
