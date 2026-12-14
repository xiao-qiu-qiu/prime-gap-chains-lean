import HFactor
import SmallProduct
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Absolute convergence and a uniform small-frequency estimate for the Euler correction. -/

noncomputable section
namespace PrimeGapChains.LocalFactors

open Finset Real Filter EulerExpansion

def tailConstant (M : ℕ) : ℝ := 5 * (2 : ℝ) ^ M * 2 ^ (2 ^ M : ℕ)

theorem tailConstant_pos (M : ℕ) : 0 < tailConstant M := by
  unfold tailConstant
  positivity

private theorem sum_sq_Ico {a : ℕ} (ha : 0 < a) (n : ℕ) (hn : a ≤ n) :
    (∑ p ∈ Ico a n, ((p : ℝ) ^ 2)⁻¹) ≤ 2 / (a : ℝ) - 2 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h : (1 : ℝ) ≤ n := by exact_mod_cast (ha.trans_le hn)
    have h' : (0 : ℝ) < n := by linarith
    have hstep : ((n : ℝ) ^ 2)⁻¹ ≤ 2 / (n : ℝ) - 2 / (n + 1 : ℝ) := by
      field_simp
      linarith
    rw [sum_Ico_succ_top hn, Nat.cast_succ]
    linarith only [ih, hstep]

private theorem sum_sq_tail {T : ℝ} (ht : 0 < T) (S : Finset ℕ)
    (hS : ∀ p ∈ S, T < (p : ℝ)) :
    (∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹) ≤ 2 / T := by
  obtain ⟨n, hn⟩ := S.exists_nat_subset_range
  let a := ⌊T⌋₊ + 1
  have hsub : S ⊆ Ico a (a + n) := by
    intro p hp
    exact mem_Ico.mpr ⟨(Nat.floor_lt ht.le).mpr (hS p hp),
      (mem_range.mp (hn hp)).trans_le (Nat.le_add_left _ _)⟩
  have hta : T < (a : ℝ) := by simpa [a] using Nat.lt_floor_add_one T
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  exact (sum_sq_Ico (by unfold a; omega : 0 < a) (a+n) (Nat.le_add_right _ _)).trans
    ((sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_left (by norm_num) ht hta.le))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → ℕ} {m : Option ℕ}
  {z : ι → ℂ} {T L : ℝ}

theorem excluded_card (m : Option ℕ) (p : ℕ) : (excluded m p).card ≤ 1 := by
  cases m <;> simp [excluded]

theorem Hfactor_norm (b : ι → ℕ) (m : Option ℕ) (hz : ∀ i, 0 ≤ (z i).re)
    {p : ℕ} (hp : p.Prime) :
    ‖Hfactor b m z p‖ ≤ 1 + variationConstant (Fintype.card ι) / p := by
  simpa only [card_univ, Hfactor] using quotient_norm_cpow (Γ := univ) b (fun i => b i % p)
    hp.two_le (excluded_card m p) (fun i _ => hz i)

theorem Hfactor_large (hb : ∀ i, (b i : ℝ) ≤ T)
    (hm : ∀ a ∈ m, (a : ℝ) ≤ T ∧ ∀ i, a ≠ b i)
    (hz : ∀ i, 0 ≤ (z i).re) {p : ℕ} (hp : p.Prime) (ht : T < (p : ℝ)) :
    ‖Hfactor b m z p - 1‖ ≤ tailConstant (Fintype.card ι) / (p : ℝ) ^ 2 := by
  have he (i : ι) : b i % p = b i := Nat.mod_eq_of_lt (Nat.cast_lt.mp ((hb i).trans_lt ht))
  have hi : Set.InjOn (fun n : ℕ => n % p) ↑(univ.image b) := by
    intro x hx y hy h
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact (he i).symm.trans (h.trans (he j))
  have ha : ∀ i ∈ univ, b i % p ∉ excluded m p := by
    intro i _
    cases m with
    | none => simp [excluded]
    | some a =>
      have hm' := hm a (by simp)
      have hma : a < p := Nat.cast_lt.mp (hm'.1.trans_lt ht)
      simpa only [excluded, mem_singleton, he, Nat.mod_eq_of_lt hma] using (hm'.2 i).symm
  simpa only [Hfactor, Function.comp_def, card_univ, tailConstant] using
    quotient_bound_cpow hi ha hp.two_le (excluded_card m p) (fun i _ => hz i)

theorem Hfactor_tail_sum (ht : 0 < T) (hb : ∀ i, (b i : ℝ) ≤ T)
    (hm : ∀ a ∈ m, (a : ℝ) ≤ T ∧ ∀ i, a ≠ b i)
    (hz : ∀ i, 0 ≤ (z i).re) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ T < (p : ℝ)) :
    ∑ p ∈ S, ‖Hfactor b m z p - 1‖ ≤ 2 * tailConstant (Fintype.card ι) / T := by
  refine (sum_le_sum (fun p hp => Hfactor_large hb hm hz (hS p hp).1 (hS p hp).2)).trans ?_
  simp only [div_eq_mul_inv, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_sq_tail ht S (fun p hp => (hS p hp).2))
    (tailConstant_pos _).le).trans_eq ?_
  ring

theorem Hfactor_tail_prod (ht : 0 < T) (hT : 2 * tailConstant (Fintype.card ι) ≤ T)
    (hb : ∀ i, (b i : ℝ) ≤ T) (hm : ∀ a ∈ m, (a : ℝ) ≤ T ∧ ∀ i, a ≠ b i)
    (hz : ∀ i, 0 ≤ (z i).re) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ T < (p : ℝ)) :
    ‖(∏ p ∈ S, Hfactor b m z p) - 1‖ ≤ 4 * tailConstant (Fintype.card ι) / T := by
  have h := S.norm_prod_one_add_sub_one_le (fun p => Hfactor b m z p - 1)
  simp only [add_sub_cancel] at h
  have he := Hfactor_tail_sum ht hb hm hz S hS
  have hn := sum_nonneg (s := S) fun p _ => norm_nonneg (Hfactor b m z p - 1)
  have ha := Real.abs_exp_sub_one_le (by rw [abs_of_nonneg hn]; exact he.trans ((div_le_one ht).mpr hT))
  rw [abs_of_nonneg hn] at ha
  exact h.trans ((le_abs_self _).trans (ha.trans
    ((mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))))

theorem Hproduct_hasProd (ht : 0 < T) (hb : ∀ i, (b i : ℝ) ≤ T)
    (hm : ∀ a ∈ m, (a : ℝ) ≤ T ∧ ∀ i, a ≠ b i) (hz : ∀ i, 0 ≤ (z i).re) :
    HasProd (fun p : Nat.Primes => Hfactor b m z p.val) (Hproduct b m z) := by
  let P := Nat.primesLE ⌊T⌋₊
  let f := fun p => ‖Hfactor b m z p - 1‖
  have hsum : Summable (fun p : Nat.Primes => ‖Hfactor b m z p.val - 1‖) := by
    apply summable_of_sum_le (fun _ => norm_nonneg _)
      (c := (∑ p ∈ P, f p) + 2 * tailConstant (Fintype.card ι) / T)
    intro U
    let S := U.image (fun p : Nat.Primes => p.val)
    have hS : ∀ p ∈ S, Nat.Prime p := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := mem_image.mp hp
      exact q.property
    have htail : ∀ p ∈ S \ P, p.Prime ∧ T < (p : ℝ) := by
      intro p hp
      obtain ⟨hs, hn⟩ := mem_sdiff.mp hp
      exact ⟨hS p hs, lt_of_not_ge (fun h =>
        hn (Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hS p hs⟩))⟩
    change (∑ p ∈ U, f p.val) ≤ _
    have he : ∑ p ∈ S, f p = ∑ p ∈ U, f p.val :=
      sum_image (g := fun p : Nat.Primes => p.val) (fun _ _ _ _ h => Subtype.ext h)
    rw [← he]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (show S ⊆ P ∪ (S \ P) by grind)
      (fun _ _ _ => norm_nonneg _))
    rw [sum_union (show Disjoint P (S \ P) from disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h)]
    exact add_le_add le_rfl (Hfactor_tail_sum ht hb hm hz _ htail)
  have h := multipliable_one_add_of_summable (f := fun p : Nat.Primes =>
    Hfactor b m z p.val - 1) hsum
  simp only [add_sub_cancel] at h
  exact h.hasProd

def frontBound (M : ℕ) : ℝ :=
  exp (variationConstant M * reciprocalConstant) * 2 ^ smallProductExponent M

def logWeight (M : ℕ) (L : ℝ) : ℝ := (1 + log L) ^ smallProductExponent M

theorem frontBound_pos (M : ℕ) : 0 < frontBound M := by
  unfold frontBound
  positivity

theorem logWeight_nonneg (M : ℕ) (hL : 1 ≤ L) : 0 ≤ logWeight M L :=
  pow_nonneg (add_nonneg zero_le_one (log_nonneg hL)) _

private theorem log_sq_bound (hL : 2 ≤ L) (n k : ℕ) (hk : k ≤ n) :
    (1 + log (L ^ 2)) ^ k ≤ 2 ^ n * (1 + log L) ^ n := by
  have hx := log_nonneg (one_le_two.trans hL)
  rw [log_pow, Nat.cast_ofNat, ← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + 2 * log L ≤ 2 * (1 + log L)) k).trans
    (pow_le_pow_right₀ (by linarith) hk)

def Hfront (b : ι → ℕ) (m : Option ℕ) (z : ι → ℂ) (L : ℝ) : ℂ :=
  ∏ p ∈ Nat.primesLE ⌊L ^ 2⌋₊, Hfactor b m z p

theorem Hfront_norm (b : ι → ℕ) (m : Option ℕ) (hz : ∀ i, 0 ≤ (z i).re) (hL : 2 ≤ L) :
    ‖Hfront b m z L‖ ≤ frontBound (Fintype.card ι) * logWeight (Fintype.card ι) L := by
  have ht : 2 ≤ L ^ 2 := by nlinarith
  refine (Finset.norm_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun _ hp => Hfactor_norm b m hz (Nat.prime_of_mem_primesLE hp))).trans ?_)
  refine (prime_product_bound ht (variationConstant_pos _).le).trans ?_
  rw [frontBound, logWeight, mul_assoc]
  exact mul_le_mul_of_nonneg_left (log_sq_bound hL _ _ (Nat.le_succ _)) (exp_pos _).le

theorem finite_Hfactor_distance (hL : 2 ≤ L) (hT : 2 * tailConstant (Fintype.card ι) ≤ L ^ 2)
    (hb : ∀ i, (b i : ℝ) ≤ L ^ 2) (hm : ∀ a ∈ m, (a : ℝ) ≤ L ^ 2 ∧ ∀ i, a ≠ b i)
    (hz : ∀ i, 0 ≤ (z i).re) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hsub : Nat.primesLE ⌊L ^ 2⌋₊ ⊆ S) :
    ‖(∏ p ∈ S, Hfactor b m z p) - Hfront b m z L‖ ≤
      (4 * tailConstant (Fintype.card ι) * frontBound (Fintype.card ι)) *
        logWeight (Fintype.card ι) L / √L := by
  let P := Nat.primesLE ⌊L ^ 2⌋₊
  have ht : 0 < L ^ 2 := by nlinarith
  have htail : ∀ p ∈ S \ P, p.Prime ∧ L ^ 2 < (p : ℝ) := by
    intro p hp
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hp
    exact ⟨hS p hs, lt_of_not_ge (fun h =>
      hn (Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hS p hs⟩))⟩
  have he := Hfactor_tail_prod ht hT hb hm hz _ htail
  have hs : √L ≤ L ^ 2 := by
    have hlt : 1 ≤ √L := by simpa using sqrt_le_sqrt (one_le_two.trans hL)
    nlinarith [sq_sqrt (show 0 ≤ L by linarith)]
  have he' := he.trans (div_le_div_of_nonneg_left
    (mul_nonneg (by norm_num) (tailConstant_pos _).le) (by positivity : 0 < √L) hs)
  rw [← prod_sdiff hsub, Hfront, ← sub_one_mul, norm_mul]
  exact (mul_le_mul he' (Hfront_norm b m hz hL) (norm_nonneg _)
    ((norm_nonneg _).trans he')).trans_eq (by ring)

theorem Hproduct_distance (hL : 2 ≤ L) (hT : 2 * tailConstant (Fintype.card ι) ≤ L ^ 2)
    (hb : ∀ i, (b i : ℝ) ≤ L ^ 2) (hm : ∀ a ∈ m, (a : ℝ) ≤ L ^ 2 ∧ ∀ i, a ≠ b i)
    (hz : ∀ i, 0 ≤ (z i).re) :
    ‖Hproduct b m z - Hfront b m z L‖ ≤
      (4 * tailConstant (Fintype.card ι) * frontBound (Fintype.card ι)) *
        logWeight (Fintype.card ι) L / √L := by
  have hprod := Hproduct_hasProd (by nlinarith : 0 < L ^ 2) hb hm hz
  apply le_of_tendsto (hprod.sub_const (Hfront b m z L)).norm
  let P := Nat.primesLE ⌊L ^ 2⌋₊
  let U : Finset Nat.Primes := P.attach.image fun p => ⟨p.val, Nat.prime_of_mem_primesLE p.property⟩
  filter_upwards [eventually_ge_atTop U] with V hV
  let S := V.image (fun p : Nat.Primes => p.val)
  have hS : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    exact q.property
  have hsub : P ⊆ S := by
    intro p hp
    exact mem_image.mpr ⟨⟨p, Nat.prime_of_mem_primesLE hp⟩,
      hV (mem_image.mpr ⟨⟨p,hp⟩, mem_attach _ _, rfl⟩), rfl⟩
  have h := finite_Hfactor_distance hL hT hb hm hz S hS hsub
  unfold S at h
  rw [prod_image (g := fun p : Nat.Primes => p.val) (fun _ _ _ _ he => Subtype.ext he)] at h
  exact h

def fullBound (M : ℕ) : ℝ := (1 + 4 * tailConstant M) * frontBound M

def variationBound (M : ℕ) : ℝ :=
  8 * tailConstant M * frontBound M + smallProductConstant M * 2 ^ smallProductExponent M

theorem fullBound_pos (M : ℕ) : 0 < fullBound M :=
  mul_pos (add_pos zero_lt_one (mul_pos (by norm_num) (tailConstant_pos M))) (frontBound_pos M)

theorem variationBound_pos (M : ℕ) : 0 < variationBound M :=
  add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) (tailConstant_pos M)) (frontBound_pos M))
    (mul_nonneg (smallProductConstant_nonneg M) (by positivity))

def CloseToFront (b : ι → ℕ) (m : Option ℕ) (L : ℝ) (F : (ι → ℂ) → ℂ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, 0 ≤ (z i).re) →
    ‖F z - Hfront b m z L‖ ≤ 4 * tailConstant (Fintype.card ι) * frontBound (Fintype.card ι) *
      logWeight (Fintype.card ι) L / √L

variable {F : (ι → ℂ) → ℂ}

theorem CloseToFront.norm (h : CloseToFront b m L F) (hL : 2 ≤ L) (hz : ∀ i, 0 ≤ (z i).re) :
    ‖F z‖ ≤ fullBound (Fintype.card ι) * logWeight (Fintype.card ι) L := by
  have hsq : 1 ≤ √L := by simpa using sqrt_le_sqrt (one_le_two.trans hL)
  have ht := tailConstant_pos (Fintype.card ι)
  have hf := frontBound_pos (Fintype.card ι)
  have hw := logWeight_nonneg (Fintype.card ι) (one_le_two.trans hL)
  unfold fullBound
  linarith only [norm_sub_norm_le (F z) (Hfront b m z L), Hfront_norm b m hz hL,
    (h z hz).trans (div_le_self (by positivity) hsq)]

theorem CloseToFront.variation (h : CloseToFront b m L F) (hL : 2 ≤ L)
    {u : ι → ℝ} (hu : ∀ i, |u i| ≤ √L) :
    ‖F (frequency L u) - F (fun _ => 0)‖ ≤
      variationBound (Fintype.card ι) * logWeight (Fintype.card ι) L / √L := by
  have h1 := one_le_two.trans hL
  have hfront := small_product_variation (Γ := univ) b (fun p i => b i % p) (excluded m)
    (show 2 ≤ L ^ 2 by nlinarith) h1 (fun p _ => excluded_card m p) (u := u) (fun i _ => hu i)
  have hfront' : ‖Hfront b m (frequency L u) L - Hfront b m (fun _ => 0) L‖ ≤
      smallProductConstant (Fintype.card ι) * (1 + log (L ^ 2)) ^
        smallProductExponent (Fintype.card ι) / √L := by
    simpa only [Hfront, Hfactor, card_univ, weight_zero] using hfront
  have hbound := hfront'.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_sq_bound hL _ _ le_rfl)
      (smallProductConstant_nonneg _)) (sqrt_nonneg _))
  have hfreq := h (frequency L u) (fun i => (frequency_bounds h1 (hu i)).1)
  have hzero := h (fun _ => 0) (fun _ => le_rfl)
  rw [norm_sub_rev] at hzero
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Hfront b m (frequency L u) L) _).trans ?_
  refine (add_le_add hfreq ((norm_sub_le_norm_sub_add_norm_sub _ (Hfront b m (fun _ => 0) L) _).trans
    (add_le_add hbound hzero))).trans_eq ?_
  unfold variationBound logWeight
  ring

/-- A common bound for a finite prime set containing all primes up to `L²`,
and for the limiting product. -/
def ProductEstimates (L : ℝ) (F : (ι → ℂ) → ℂ) : Prop :=
  (∀ z : ι → ℂ, (∀ i, 0 ≤ (z i).re) →
    ‖F z‖ ≤ fullBound (Fintype.card ι) * logWeight (Fintype.card ι) L) ∧
  (∀ u : ι → ℝ, (∀ i, |u i| ≤ √L) →
    ‖F (frequency L u) - F (fun _ => 0)‖ ≤
      variationBound (Fintype.card ι) * logWeight (Fintype.card ι) L / √L)

theorem CloseToFront.estimates (h : CloseToFront b m L F) (hL : 2 ≤ L) :
    ProductEstimates L F :=
  ⟨fun _ hz => h.norm hL hz, fun _ hu => h.variation hL hu⟩

/-- For fixed dimension and box constant, the cutoff in `L` is independent of
the shifts, the optional mark, the finite prime set and the frequencies. -/
theorem eventually_Hproduct (ι : Type*) [Fintype ι] [DecidableEq ι] (H : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (b : ι → ℕ) (m : Option ℕ),
      (∀ i, (b i : ℝ) ≤ H * L) → (∀ a ∈ m, (a : ℝ) ≤ H * L ∧ ∀ i, a ≠ b i) →
      (∀ z : ι → ℂ, (∀ i, 0 ≤ (z i).re) →
        HasProd (fun p : Nat.Primes => Hfactor b m z p.val) (Hproduct b m z)) ∧
      ProductEstimates L (Hproduct b m) ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Nat.primesLE ⌊L ^ 2⌋₊ ⊆ S →
        ProductEstimates L (fun z => ∏ p ∈ S, Hfactor b m z p) := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop H,
    eventually_ge_atTop (2 * tailConstant (Fintype.card ι))] with L hl hH hT
  intro b m hb hm
  have hL : 2 ≤ L ^ 2 := by nlinarith
  have hT' : 2 * tailConstant (Fintype.card ι) ≤ L ^ 2 := hT.trans (by nlinarith)
  have hbox : H * L ≤ L ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hH (by linarith)
  have hb' : ∀ i, (b i : ℝ) ≤ L ^ 2 := fun i => (hb i).trans hbox
  have hm' : ∀ a ∈ m, (a : ℝ) ≤ L ^ 2 ∧ ∀ i, a ≠ b i :=
    fun a ha => ⟨(hm a ha).1.trans hbox, (hm a ha).2⟩
  refine ⟨fun _ hz => Hproduct_hasProd (by linarith : 0 < L ^ 2) hb' hm' hz,
    CloseToFront.estimates (b := b) (m := m) (fun _ hz => Hproduct_distance hl hT' hb' hm' hz) hl,
    ?_⟩
  intro S hs hsub
  exact CloseToFront.estimates (b := b) (m := m)
    (fun _ hz => finite_Hfactor_distance hl hT' hb' hm' hz S hs hsub) hl

end PrimeGapChains.LocalFactors
