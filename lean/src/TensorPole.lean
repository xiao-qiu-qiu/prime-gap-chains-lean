import GroupDerivative
import PairIntegral
import DensityAsymptotic

/-! Pole constants for products of one-dimensional test functions. -/

open MeasureTheory Finset
noncomputable section

namespace PrimeGapChains

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → ℝ → ℝ}

private def tensorEntry (G : ι → ℝ → ℝ) (l : List ι) (i : ι) (t : ℝ) : ℝ :=
  if i ∈ l then -deriv (G i) t else G i t

private theorem iterNeg_tensor (hd : ∀ i, Differentiable ℝ (G i)) {l : List ι}
    (hl : l.Nodup) (x : ι → ℝ) :
    iterNeg l (fun y => ((∏ i, G i (y i) : ℝ) : ℂ)) x =
      ((∏ i, tensorEntry G l i (x i) : ℝ) : ℂ) := by
  induction l generalizing x with
  | nil => simp [iterNeg, tensorEntry]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    let B := ∏ j ∈ univ.erase i, tensorEntry G l j (x j)
    have he (t : ℝ) : iterNeg l (fun y => ((∏ j, G j (y j) : ℝ) : ℂ)) (x + t • Pi.single i 1) =
        (G i (x i + t) : ℂ) * B := by
      rw [ih hl, ← mul_prod_erase _ _ (mem_univ i), Complex.ofReal_mul]
      refine congrArg₂ (· * ·) ?_ (congrArg Complex.ofReal ?_)
      · simp [tensorEntry, hi]
      · refine prod_congr rfl fun j hj => ?_
        simp [Pi.single_eq_of_ne (ne_of_mem_erase hj)]
    have hderiv : HasDerivAt (fun t : ℝ => (G i (x i + t) : ℂ))
        ((deriv (G i) (x i) : ℝ) : ℂ) 0 := by
      have h := (hd i (x i + 0)).hasDerivAt.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add (x i))
      simpa [Function.comp_def] using h.ofReal_comp
    rw [iterNeg]
    simp_rw [he]
    rw [(hderiv.mul_const (B : ℂ)).deriv, ← neg_mul, ← mul_prod_erase _ _ (mem_univ i),
      Complex.ofReal_mul]
    refine congrArg₂ (· * ·) ?_ (congrArg Complex.ofReal ?_)
    · simp [tensorEntry]
    · refine prod_congr rfl fun j hj => ?_
      simp [tensorEntry, ne_of_mem_erase hj]

theorem fullNeg_tensor (hd : ∀ i, Differentiable ℝ (G i)) (x : ι → ℝ) :
    fullNeg (fun y => ∏ i, G i (y i)) x = ((∏ i, -deriv (G i) (x i) : ℝ) : ℂ) := by
  rw [fullNeg, iterNeg_tensor hd (nodup_toList _)]
  simp [tensorEntry]

variable {Φ : SchwartzMap (Frequency ι) ℂ} {b : ι → ℕ}

theorem poleConstant_tensor (hd : ∀ i, Differentiable ℝ (G i))
    (hf : ∀ x : ι → ℝ, ((∏ i, G i (x i) : ℝ) : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x))
    (hb : ∀ y ∈ univ.image b, #{i | b i = y} ≤ 2) :
    poleConstant Φ b = ∫ s in pairDomain b, ∏ i, -deriv (G i) (pairPoint b s i) := by
  have h := (integral_poleKernel_iterNeg b hf hb (nodup_toList univ) (toList_toFinset _)).2
  rw [poleConstant, h]
  have ht (s : ↥(pairs b) → ℝ) :
      iterNeg univ.toList (fun x => ((∏ i, G i (x i) : ℝ) : ℂ)) (pairPoint b s) =
        ((∏ i, -deriv (G i) (pairPoint b s i) : ℝ) : ℂ) :=
    fullNeg_tensor hd _
  simp_rw [ht]
  rw [integral_complex_ofReal, Complex.ofReal_re]

theorem poleConstant_tensor_singleton (hd : ∀ i, Differentiable ℝ (G i))
    (hf : ∀ x : ι → ℝ, ((∏ i, G i (x i) : ℝ) : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x))
    (hb : ∀ y ∈ univ.image b, #{i | b i = y} ≤ 2)
    (hzero : ∀ i, deriv (G i) 0 = 0) (hs : ∃ y ∈ univ.image b, #{i | b i = y} = 1) :
    poleConstant Φ b = 0 := by
  obtain ⟨y, hy, hs⟩ := hs
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  have hn : b i ∉ pairs b := by simp [pairs, hs]
  have h (s : ↥(pairs b) → ℝ) : (∏ j, -deriv (G j) (pairPoint b s j)) = 0 :=
    prod_eq_zero (mem_univ i) (by simp [pairPoint, hn, hzero])
  rw [poleConstant_tensor hd hf hb]
  simp [h]

theorem poleConstant_tensor_pairs (hd : ∀ i, Differentiable ℝ (G i))
    (hf : ∀ x : ι → ℝ, ((∏ i, G i (x i) : ℝ) : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x))
    (hb : ∀ y ∈ univ.image b, #{i | b i = y} = 2) :
    poleConstant Φ b = ∏ y ∈ univ.image b, ∫ t in Set.Ioi (0 : ℝ),
      ∏ i with b i = y, -deriv (G i) t := by
  have he : pairs b = univ.image b := filter_true_of_mem hb
  have hm (i : ι) (_ : i ∈ (univ : Finset ι)) : b i ∈ pairs b :=
    he.symm ▸ mem_image_of_mem b (mem_univ i)
  let g := fun y : ↥(pairs b) => fun t : ℝ => ∏ i with b i = y.val, -deriv (G i) t
  have h (s : ↥(pairs b) → ℝ) :
      (∏ i, -deriv (G i) (pairPoint b s i)) = ∏ y : ↥(pairs b), g y (s y) := by
    rw [← prod_fiberwise_of_maps_to hm, ← prod_attach]
    refine prod_congr rfl fun y _ => ?_
    unfold g
    refine prod_congr rfl fun i hi => ?_
    simp [pairPoint, (mem_filter.mp hi).2, y.property]
  rw [poleConstant_tensor hd hf (fun y hy => (hb y hy).le)]
  simp_rw [h]
  rw [pairDomain, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (E := fun _ : ↥(pairs b) => ℝ) g, ← he, ← prod_attach (pairs b)]
  rfl

end PrimeGapChains
