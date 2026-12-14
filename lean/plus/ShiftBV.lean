import ShiftBVDefs
import CollisionSieve

open Finset Filter Real
open scoped Classical
noncomputable section
namespace PrimeGapChains

private theorem marked_bv_weight (ι : Type*) [Fintype ι] (A : ℕ) {s H : ℝ}
    (hs : 0 < s) (hs' : s < 1 / 2) (hH : 0 ≤ H) :
    ∀ᶠ X : ℝ in atTop, ∀ (D : Finset (ι → ℕ)) (b : ι → ℕ) (a : ℕ),
      (a : ℝ) ≤ H * log X → (∀ d ∈ D, ∀ i, Squarefree (d i)) →
      (∀ d ∈ D, ((∏ i, d i : ℕ) : ℝ) ≤ X ^ s) →
      1 / X * (∑ d ∈ D, 4 ^ (univ.lcm d).primeFactors.card *
        |markedTupleCount X d b a - markedTupleMain X d b a|) ≤ 1 / log X ^ A := by
  let B := 2 ^ Fintype.card ι * 4
  have hs₁ : s < 1 := by linarith
  obtain ⟨C, hC, hbv⟩ := weighted_bv A B hs hs'
  filter_upwards [hbv, absorb_reuse A B hs₁, eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_ge_atTop (C + H * 2 ^ B)] with X hv he hx hc
  intro D b a ha hsq hsupp
  have hx₀ : 0 < X := by linarith
  have hx₁ : 1 < X := by linarith
  have hl := log_pos hx₁
  have hle : X ^ s ≤ X := Real.rpow_le_self_of_one_le hx₁.le hs₁.le
  have hq := supported_lcm hsq hsupp
  let E := fun d => |markedTupleCount X d b a - markedTupleMain X d b a|
  obtain ⟨r, hr, hr'⟩ := worst_residues (X := X) D E (a : ℝ) (fun d hd =>
    markedTupleCount_error b a hx (hsq d hd)
      (((Nat.cast_le.mpr (mem_Icc.mp (hq d hd)).2).trans (Nat.floor_le (by positivity))).trans hle))
  have h := group_tuples D _ hsq hq (fun d => 4 ^ (univ.lcm d).primeFactors.card * E d)
    (fun q => 4 ^ q.primeFactors.card * (apError X q (r q) + a))
    (fun q _ => mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)))
    (fun d hd => mul_le_mul_of_nonneg_left (hr' d hd) (by positivity))
  have hmul (q : ℕ) :
      ((2 ^ Fintype.card ι : ℕ) : ℝ) ^ q.primeFactors.card *
          (4 ^ q.primeFactors.card * (apError X q (r q) + a)) =
        (B : ℝ) ^ q.primeFactors.card * (apError X q (r q) + a) := by
    rw [← mul_assoc, ← mul_pow]
    simp only [B, Nat.cast_mul, Nat.cast_ofNat]
  simp_rw [hmul] at h
  simp only [mul_add, sum_add_distrib, ← sum_mul] at h
  rw [← mul_le_mul_iff_right₀ hl, ← mul_assoc, ← mul_div_assoc, mul_one]
  refine (mul_le_mul_of_nonneg_left h (div_nonneg hl.le hx₀.le)).trans ?_
  refine le_trans ?_ (show (C + H * 2 ^ B) / log X ^ A ≤ log X * (1 / log X ^ A) by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hc (by positivity))
  rw [mul_add, add_div]
  refine add_le_add (hv r (fun q _ => hr q)) ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity))
    (div_nonneg hl.le hx₀.le)).trans ?_
  convert mul_le_mul_of_nonneg_left he hH using 1 <;> ring

theorem sift_bv (ι : Type*) [Fintype ι] (A : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ X : ℝ in atTop, ∀ (D : Finset ℕ) (Q : Finset (ι → ℕ)) (b : ι → ℕ) (a t : ℕ),
      (a : ℝ) ≤ H * log X →
      (∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ X ^ (0.499999 : ℝ)) →
      (∀ g ∈ Q, (∀ i, Squarefree (g i)) ∧ ((∏ i, g i : ℕ) : ℝ) ≤ X ^ (0.00000075 : ℝ)) →
      (1 / X) * (∑ d ∈ D, (4 : ℝ) ^ d.primeFactors.card *
        ∑ g ∈ Q, |markedTupleCount X (extendTuple g d) (extendTuple b t) a -
          markedTupleMain X (extendTuple g d) (extendTuple b t) a|) ≤ 1 / log X ^ A := by
  filter_upwards [marked_bv_weight (Option ι) A (by norm_num : (0 : ℝ) < 0.499999 + 0.00000075)
    (by norm_num) hH, eventually_gt_atTop 0] with X hb hx
  intro D Q b a t ha hD hQ
  let e (v : ℕ × (ι → ℕ)) := extendTuple v.2 v.1
  have hi : Function.Injective e := fun _ _ h =>
    Prod.ext (congrFun h none) (funext fun i => congrFun h (some i))
  let T := (D ×ˢ Q).image e
  have hsq (v : Option ι → ℕ) (hv : v ∈ T) (i : Option ι) : Squarefree (v i) := by
    obtain ⟨⟨d,g⟩,h,rfl⟩ := mem_image.mp hv
    obtain ⟨hd,hg⟩ := mem_product.mp h
    cases i with
    | none => exact (hD d hd).1
    | some i => exact (hQ g hg).1 i
  have hsize (v : Option ι → ℕ) (hv : v ∈ T) :
      ((∏ i, v i : ℕ) : ℝ) ≤ X ^ ((0.499999 : ℝ) + 0.00000075) := by
    obtain ⟨⟨d,g⟩,h,rfl⟩ := mem_image.mp hv
    obtain ⟨hd,hg⟩ := mem_product.mp h
    rw [Fintype.prod_option, Nat.cast_mul, rpow_add hx]
    exact mul_le_mul (hD d hd).2 (hQ g hg).2 (by positivity) (by positivity)
  refine le_trans ?_ (hb T (extendTuple b t) a ha hsq hsize)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold T
  rw [sum_image hi.injOn, sum_product]
  refine sum_le_sum fun d hd => ?_
  rw [mul_sum]
  refine sum_le_sum fun g hg => ?_
  have ht : e (d,g) ∈ T := mem_image_of_mem e (mem_product.mpr ⟨hd,hg⟩)
  have h₀ := (tuple_lcm_squarefree (s := univ) (fun i _ => hsq _ ht i)).ne_zero
  have hdvd : d ∣ univ.lcm (e (d,g)) := dvd_lcm (mem_univ none)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (card_le_card (Nat.primeFactors_mono hdvd h₀)))
    (abs_nonneg _)

theorem sift_tail (ι : Type*) [Fintype ι] (A : ℕ) :
    ∃ L : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (J : ℕ) (Q : Finset (ι → ℕ)),
      log X ^ L ≤ (2 : ℝ) ^ J →
      (∀ g ∈ Q, (∀ i, Squarefree (g i)) ∧ ((∏ i, g i : ℕ) : ℝ) ≤ X) →
      (∑ g ∈ Q, if J ≤ (univ.lcm g).primeFactors.card then
        (1 : ℝ) / (univ.lcm g).totient else 0) ≤ 1 / log X ^ A := by
  let B := 2 ^ Fintype.card ι * 2
  let M := B * 2
  refine ⟨1 + M + A, ?_⟩
  filter_upwards [eventually_ge_atTop 2, tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop ((2 : ℝ) ^ M)] with X hx hl hM
  intro J Q hJ hQ
  let T := Q.image (fun g => univ.lcm g)
  have hsq (g : ι → ℕ) (hg : g ∈ Q) := (hQ g hg).1
  have ht (q : ℕ) (hq : q ∈ T) : Squarefree q ∧ (q : ℝ) ≤ X := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hq
    exact ⟨tuple_lcm_squarefree (fun i _ => hsq g hg i),
      (Nat.cast_le.mpr (tuple_lcm_le_prod (fun i _ =>
        Nat.pos_of_ne_zero (hsq g hg i).ne_zero))).trans (hQ g hg).2⟩
  have hl₀ := zero_lt_one.trans_le hl
  apply (mul_le_mul_iff_right₀ (show 0 < (2 : ℝ) ^ J by positivity)).mp
  rw [mul_sum, mul_one_div]
  refine (group_tuples Q T hsq (fun g hg => mem_image_of_mem _ hg) _
    (fun q => (2 : ℝ) ^ q.primeFactors.card / q.totient) (fun _ _ => by positivity) ?_).trans ?_
  · intro g _
    split
    · rename_i h
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)
    · rw [mul_zero]
      positivity
  · have h := SiftCollision.reciprocal_totient hx B ht
    have he (q : ℕ) :
        ((2 ^ Fintype.card ι : ℕ) : ℝ) ^ q.primeFactors.card *
            (2 ^ q.primeFactors.card / (q.totient : ℝ)) =
          (B : ℝ) ^ q.primeFactors.card / q.totient := by
      rw [← mul_div_assoc, ← mul_pow]
      simp only [B, Nat.cast_mul, Nat.cast_ofNat]
    simp_rw [he]
    refine h.trans ((le_div_iff₀ (by positivity)).mpr (le_trans ?_ hJ))
    rw [pow_add (log X) (1 + M) A, pow_add (log X) 1 M, pow_one]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ (2 * log X) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hM (by positivity)

end PrimeGapChains
