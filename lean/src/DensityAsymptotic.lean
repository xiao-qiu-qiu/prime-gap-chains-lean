import ScaledEuler
import PoleFibers

open Filter Finset MeasureTheory Real
open scoped Topology
noncomputable section
namespace PrimeGapChains
open EulerExpansion LocalFactors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def poleConstant (Φ : SchwartzMap (Frequency ι) ℂ) (b : ι → ℕ) : ℝ :=
  (∫ u, Φ u * poleKernel b u).re

theorem poleConstant_congr (Φ : SchwartzMap (Frequency ι) ℂ) {b b' : ι → ℕ}
    (h : ∀ i j, b i = b j ↔ b' i = b' j) :
    poleConstant Φ b = poleConstant Φ b' := by
  rw [poleConstant, poleConstant, poleKernel_congr h]

omit [DecidableEq ι] in
private theorem global_error_bound {L A B U : ℝ} {D M N J : ℕ} {u : Frequency ι}
    (hl : 1 ≤ L) (hA : 0 < A) (hU : 0 < U)
    {x y z : ℂ} (hx : ‖x‖ ≤ A * L ^ N) (hy : ‖y‖ ≤ U * (1 + log L) ^ J)
    (hz : ‖z‖ ≤ B * (1 + ‖u‖) ^ D) (hM : M = N + J) :
    ‖x - y * z‖ ≤ (A + U * B) * L ^ M * (1 + ‖u‖) ^ D := by
  have hl₀ := zero_lt_one.trans_le hl
  have hlog : 0 ≤ 1 + log L := by linarith [log_nonneg hl]
  have hly : (1 + log L) ^ J ≤ L ^ M :=
    (pow_le_pow_left₀ hlog (by linarith [log_le_sub_one_of_pos hl₀] : 1 + log L ≤ L) _).trans
      (pow_le_pow_right₀ hl (by omega))
  have hnorm : 1 ≤ (1 + ‖u‖) ^ D := one_le_pow₀ (by simp)
  have hN : L ^ N ≤ L ^ M := pow_le_pow_right₀ hl (by omega)
  rw [add_mul, add_mul]
  apply (norm_sub_le _ _).trans
  refine add_le_add (hx.trans ?_) ?_
  · exact (mul_le_mul_of_nonneg_left hN hA.le).trans
      (le_mul_of_one_le_right (by positivity) hnorm)
  rw [norm_mul]
  have hy' := hy.trans (mul_le_mul_of_nonneg_left hly hU.le)
  exact (mul_le_mul hy' hz (norm_nonneg _) (by positivity)).trans_eq (by ring)

omit [DecidableEq ι] in
private theorem integral_difference (Φ : SchwartzMap (Frequency ι) ℂ)
    {g h : Frequency ι → ℂ} {z w : ℂ}
    (hg : Integrable (fun u => Φ u * g u)) (hh : Integrable (fun u => Φ u * h u)) :
    (∫ u, Φ u * (z * g u - w * h u)) =
      z * (∫ u, Φ u * g u) - w * (∫ u, Φ u * h u) := by
  simp_rw [mul_sub, mul_left_comm (Φ _) z, mul_left_comm (Φ _) w]
  rw [integral_sub (hg.const_mul _) (hh.const_mul _), integral_const_mul, integral_const_mul]

theorem density_asymptotic (H : ℝ) {s : ℝ} {F : (ι → ℝ) → ℝ}
    (hs : simplexSupport s F) (Φ : SchwartzMap (Frequency ι) ℂ)
    (hf : ∀ x, (F x : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (b : ι → ℕ) (m : Option ℕ),
      (∀ i, (b i : ℝ) ≤ H * log X) → (∀ a ∈ m, (a : ℝ) ≤ H * log X) →
      ∀ {r : ℕ} (a : Fin r → ℕ), EnumeratesShifts a b m →
      |log X ^ (univ.image b).card * markScale X m * arithmeticDensity X s F b m -
        singularSeries a * poleConstant Φ b| < ε := by
  obtain ⟨C,hC,hz⟩ := eventually_B_frequency ι
  obtain ⟨B,hB,D,hp⟩ := norm_poleKernel_le ι
  let M := Fintype.card ι
  let J := smallProductExponent M
  let N := M + exponent ι
  have hU := fullBound_pos M
  have hV := variationBound_pos M
  let A : ℝ := 2 ^ exponent ι
  have hA : 0 < A := by unfold A; positivity
  let K := (variationBound M + fullBound M * (1 + C)) * B
  have hK : 0 ≤ K := by unfold K; positivity
  have hi := eventually_integral_error Φ (show 0 < A + fullBound M * B by positivity)
    hK D (N+J) J hε
  filter_upwards [eventually_ge_atTop 2, tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually hz, tendsto_log_atTop.eventually (eventually_Hproduct ι H),
    eventually_euler_integral ι, tendsto_log_atTop.eventually hi] with X hx hl hζ hH hI herr
  intro b m hb hm r a ha
  have hl' := zero_lt_one.trans_le hl
  obtain ⟨hprod,hest,_⟩ := hH b m hb (fun y hy =>
    ⟨hm y hy, fun i => (ha.fresh y hy i).symm⟩)
  have hzpos (u : Frequency ι) (i : ι) : 0 < (spectral X u i).re := by
    rw [spectral_re]
    positivity
  have hh (u : Frequency ι) := hprod (spectral X u) (fun i => (hzpos u i).le)
  have hmprod (u : Frequency ι) : Multipliable (primeFactor b m (spectral X u)) :=
    (hasProd_primeFactor b m (fun i => (hzpos u i).le) (hh u)
      (B_hasProd univ b (spectral X u) (fun i _ => hzpos u i))).multipliable
  obtain ⟨hmg, hbound, heq⟩ := hI b m hmprod
  let g (u : Frequency ι) := eulerValue b m (spectral X u)
  let Z := Hproduct b m (fun _ => 0)
  have hZ : ‖Z‖ ≤ fullBound M * (1 + log (log X)) ^ J := hest.1 _ (by simp)
  let f (u : Frequency ι) := scaledValue X b m u - Z * poleKernel b u
  have hfmeas : Measurable f := (measurable_const.mul hmg).sub
    (measurable_const.mul (continuous_poleKernel b).measurable)
  have hfg (u : Frequency ι) :
      ‖f u‖ ≤ (A + fullBound M * B) * log X ^ (N+J) * (1 + ‖u‖) ^ D :=
    global_error_bound hl hA hU (scaledValue_growth hx hl b m u (hbound u))
      hZ (hp b u) rfl
  have hfi (u : Frequency ι) (hu : ∀ i, |2 * π * u i| ≤ √(log X)) :
      ‖f u‖ ≤ K * ((1 + log (log X)) ^ J / √(log X)) * (1 + ‖u‖) ^ D := by
    apply (scaledValue_box hx hl hu (hh u) hest (hζ b u hu)).trans
    have hw := logWeight_nonneg M hl
    refine (mul_le_mul_of_nonneg_left (hp b u) (by positivity)).trans_eq ?_
    unfold K J M logWeight
    ring
  have herror := herr f hfmeas hfg hfi
  have hg : Integrable (fun u => Φ u * g u) :=
    schwartz_mul_integrable Φ 0 (B := A * log X ^ exponent ι) hmg
      (fun u => by simpa using hbound u)
  have hk := schwartz_mul_integrable Φ D (continuous_poleKernel b).measurable (hp b)
  unfold f scaledValue Z at herror
  rw [integral_difference Φ hg hk, Hproduct_zero ha] at herror
  have he := heq s F Φ hs hf
  change (arithmeticDensity X s F b m : ℂ) = ∫ u, Φ u * g u at he
  rw [← he] at herror
  refine lt_of_le_of_lt ?_ herror
  apply le_trans _ (Complex.abs_re_le_norm _)
  simp [poleConstant, ← Complex.ofReal_pow]

end PrimeGapChains
