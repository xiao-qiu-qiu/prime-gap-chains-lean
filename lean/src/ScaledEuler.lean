import EulerIntegral
import LargeProduct
import ZetaFrequency
import SingularIdentification
import IntegralError

open Filter Finset MeasureTheory Real
open scoped Topology
noncomputable section
namespace PrimeGapChains
open EulerExpansion LocalFactors

def markScale (X : ℝ) (m : Option ℕ) : ℝ :=
  match m with
  | none => 1
  | some _ => mainTerm X

theorem markScale_bounds {X : ℝ} (hx : 2 ≤ X) (hl : 1 ≤ log X) (m : Option ℕ) :
    ‖(markScale X m : ℂ)‖ ≤ 1 ∧ ‖(markScale X m : ℂ) - 1‖ ≤ 1 / √(log X) := by
  cases m with
  | none => simp [markScale, sqrt_nonneg]
  | some a =>
    have hx' : 0 < X := by linarith
    have hlog := log_mul (by norm_num : (2 : ℝ) ≠ 0) hx'.ne'
    have hl' : 0 < log X := by linarith
    have hl₂ : 0 < log (2*X) := log_pos (by linarith)
    obtain ⟨h₁, h₂⟩ := mainTerm_bounds hx
    have h₀ : 0 ≤ mainTerm X := (div_nonneg hl'.le hl₂.le).trans h₁
    have hs : √(log X) ≤ log (2*X) := (sqrt_le_self_iff.mpr (Or.inr hl)).trans
      (by linarith [log_nonneg (show (1:ℝ) ≤ 2 by norm_num)])
    rw [markScale, Complex.norm_of_nonneg h₀, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h₂), neg_sub]
    refine ⟨h₂, (sub_le_sub_left h₁ 1).trans ?_⟩
    rw [show 1 - log X / log (2*X) = log 2 / log (2*X) by field_simp; linarith]
    exact div_le_div₀ zero_le_one
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) (by positivity) hs

private theorem scaled_error {A B Z E : ℂ} {C V U R L : ℝ}
    (hA : ‖A‖ ≤ 1) (ha : ‖A - 1‖ ≤ 1 / √L)
    (hB : ‖B‖ ≤ U * R) (hBZ : ‖B - Z‖ ≤ V * R / √L) (hE : ‖E‖ ≤ C / √L) :
    ‖A * B * (1 + E) - Z‖ ≤ (V + U * (1 + C)) * (R / √L) := by
  have he : ‖A * E‖ ≤ C / √L := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans hE
  have hsum := (norm_add_le (A - 1) (A * E)).trans (add_le_add ha he)
  rw [show A * B * (1 + E) - Z = (B-Z) + B * ((A-1) + A*E) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact (add_le_add hBZ (mul_le_mul hB hsum (norm_nonneg _) ((norm_nonneg _).trans hB))).trans_eq
    (by ring)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def scaledValue (X : ℝ) (b : ι → ℕ) (m : Option ℕ) (u : Frequency ι) : ℂ :=
  (log X : ℂ) ^ (univ.image b).card * markScale X m * eulerValue b m (spectral X u)

theorem scaledValue_box {X C : ℝ} (hx : 2 ≤ X) (hl : 1 ≤ log X)
    {b : ι → ℕ} {m : Option ℕ} {u : Frequency ι}
    (hu : ∀ i, |2 * π * u i| ≤ √(log X))
    (hprod : HasProd (fun p : Nat.Primes => Hfactor b m (spectral X u) p.val)
      (Hproduct b m (spectral X u)))
    (h : ProductEstimates (log X) (Hproduct b m))
    (hz : ∃ E : ℂ, ‖E‖ ≤ C / √(log X) ∧
      HasProd (fun p : Nat.Primes => B p.val univ b (weight p.val (spectral X u)))
      ((log X : ℂ) ^ (-((univ.image b).card : ℤ)) * (1 + E) * poleKernel b u)) :
    ‖scaledValue X b m u - Hproduct b m (fun _ => 0) * poleKernel b u‖ ≤
      (variationBound (Fintype.card ι) + fullBound (Fintype.card ι) * (1 + C)) *
        (logWeight (Fintype.card ι) (log X) / √(log X)) * ‖poleKernel b u‖ := by
  have hl' : 0 < log X := by linarith
  have hpos (i) : 0 ≤ (spectral X u i).re := by rw [spectral_re]; positivity
  obtain ⟨E,hE,hB⟩ := hz
  have hp := hasProd_primeFactor b m hpos hprod hB
  have he : scaledValue X b m u =
      (markScale X m * Hproduct b m (spectral X u) * (1 + E)) * poleKernel b u := by
    have hne : (log X : ℂ) ≠ 0 := by exact_mod_cast hl'.ne'
    rw [scaledValue, eulerValue, hp.tprod_eq, zpow_neg, zpow_natCast]
    field_simp
  have hf : frequency (log X) (fun i => -(2 * π * u i)) = spectral X u := by
    funext i
    simp only [frequency, spectral, freqWeight, Complex.ofReal_neg]
    ring
  have hd := h.2 (fun i => -(2 * π * u i)) (by simpa using hu)
  rw [hf] at hd
  obtain ⟨ha,ha'⟩ := markScale_bounds hx hl m
  rw [he, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (scaled_error ha ha' (h.1 _ hpos) hd hE) (norm_nonneg _)

theorem scaledValue_growth {X : ℝ} (hx : 2 ≤ X) (hl : 1 ≤ log X)
    (b : ι → ℕ) (m : Option ℕ) (u : Frequency ι)
    (h : ‖eulerValue b m (spectral X u)‖ ≤ 2 ^ exponent ι * log X ^ exponent ι) :
    ‖scaledValue X b m u‖ ≤ 2 ^ exponent ι * log X ^ (Fintype.card ι + exponent ι) := by
  have hl' : 0 < log X := by linarith
  have hn : (univ.image b).card ≤ Fintype.card ι := card_image_le.trans (card_le_univ _)
  rw [scaledValue, norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hl'.le]
  have ht := (mul_le_of_le_one_right (pow_nonneg hl'.le _)
    (markScale_bounds hx hl m).1).trans (pow_le_pow_right₀ hl hn)
  exact (mul_le_mul ht h (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring)

end PrimeGapChains
