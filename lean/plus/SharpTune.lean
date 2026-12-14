import SharpPair

open Finset Filter Real
open scoped ContDiff Topology
namespace PrimeGapChains

variable {κ : Type} [Fintype κ] [DecidableEq κ] {ξ Λ : κ → ℝ} {η : ℝ}

omit [DecidableEq κ] in
private theorem sharp_cutoff (Λ : κ → ℝ) (hη : 0 < η) :
    ∃ ρ τ : ℝ, ∃ F : ℝ → ℝ, 0 < ρ ∧ 0 < τ ∧ 2 * τ < 0.0000005 ∧
      2 * τ + 2 * ρ < 1 / 2 ∧ HasCompactSupport F ∧ ContDiff ℝ ∞ F ∧
      F 0 = 1 ∧ deriv F 0 = 0 ∧ (∀ t, ρ ≤ t → F t = 0) ∧ 0 < energy F ∧
      ∀ c, energy F * Λ c ^ 2 < 4 * Λ c ^ 2 + η / 2 := by
  let B := (∑ c, Λ c ^ 2) + 1
  have hB : 0 < B := by unfold B; positivity
  let δ := η / (4 * B)
  have hδ : 0 < δ := by unfold δ; positivity
  let ρ := 1 / (4 + δ)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hr : ρ < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  let τ := min 0.0000002 ((1 / 4 - ρ) / 2)
  have hτ : 0 < τ := lt_min (by norm_num) (by linarith)
  obtain ⟨F,hc,hs,h0,hv,hd,hp,he⟩ := exists_smooth_channel (a := 0) le_rfl hρ hδ
  refine ⟨ρ,τ,F,hρ,hτ,?_,?_,hc,hs,h0,hd 0 le_rfl (.inl le_rfl),hv,hp,?_⟩
  · linarith [show τ ≤ 0.0000002 from min_le_left _ _]
  · linarith [show τ ≤ (1 / 4 - ρ) / 2 from min_le_right _ _]
  intro c
  have he' : energy F < 4 + δ + δ := by simpa [energy, ρ] using he
  have hb : Λ c ^ 2 < B := lt_add_of_le_of_pos
    (single_le_sum (fun i _ => sq_nonneg (Λ i)) (mem_univ c)) zero_lt_one
  have heq : δ * B = η / 4 := by unfold δ; field_simp
  linarith [mul_le_mul_of_nonneg_right he'.le (sq_nonneg (Λ c)), mul_lt_mul_of_pos_left hb hδ]

private theorem sharp_boundary_small (A : ℝ) (hη : 0 < η) :
    ∀ᶠ M : ℕ in atTop, A * (1 / 2 : ℝ) ^ M < η := by
  have ht : Tendsto (fun M : ℕ => A * (1 / 2 : ℝ) ^ M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).const_mul A
  exact ht.eventually (gt_mem_nhds hη)

/-- Fix one weight before taking the scale limit. Both second-moment constants
use the same deletion ratio and the same degree box. -/
theorem exists_sharp_tuned (hξ : ∀ c, 0 < ξ c) (hΛ : ∀ c, 0 ≤ Λ c) (hη : 0 < η) :
    ∃ t : Tuned ξ Λ η, 2 * (∑ i, (t.d i : ℝ) * t.b i) < 0.0000005 ∧
      ∀ c, 3.9989 * ξ c ^ 2 * coeffMass t.w t.d
        ((deleteCoeff (t.T c))^[2] (powerCoeff t.d t.a)) / t.Z < 3.999 * Λ c ^ 2 + η / 2 := by
  obtain ⟨ρ,τ,F,hρ,hτ,hsmall,hpair,hc,hs,h0,hd0,hv,hE,hcut⟩ := sharp_cutoff Λ hη
  obtain ⟨N,hN⟩ := (eventually_regional_budget hξ hΛ hτ).exists
  let B (c : κ) (q : ℕ) := 2 * (1 + |√(Λ c / ξ c) - 1|) ^ (2 * q) *
    (Fintype.card (κ × Fin N) : ℝ)
  have h1 := eventually_all.mpr fun c : κ => sharp_boundary_small (ξ c * B c 1) hη
  have h2 := eventually_all.mpr fun c : κ =>
    sharp_boundary_small ((energy F + 4) * ξ c ^ 2 * B c 2) (half_pos hη)
  obtain ⟨M,hM1,hM2⟩ := (h1.and h2).exists
  obtain ⟨G,b,d,a,h⟩ := hN M
  let w := fun i : κ × Fin N => ξ i.1 * energy (G i)
  let T := fun c : κ => univ.filter fun i : κ × Fin N => i.1 = c
  let Z := coeffMass w d (powerCoeff d a)
  have hw (i : κ × Fin N) : 0 ≤ w i := (mul_pos (hξ i.1) (h.energy_pos i)).le
  have hratio (c : κ) (q : ℕ) (hq : q ≤ 2) :
      |coeffMass w d ((deleteCoeff (T c))^[q] (powerCoeff d a)) / Z -
        (1 + ∑ i ∈ T c, a i) ^ (2 * q)| ≤ B c q * (1 / 2 : ℝ) ^ M := by
    have he := coeffMass_delete_ratio (T c) hq hw h.degree
    unfold T at he
    rw [h.abs_sum c] at he
    exact he
  have hsecond (c : κ) (A : ℝ) (hA : 0 < A) (hA' : A ≤ energy F + 4) :
      A * ξ c ^ 2 * coeffMass w d ((deleteCoeff (T c))^[2] (powerCoeff d a)) / Z <
        A * Λ c ^ 2 + η / 2 := by
    have hp : 0 < A * ξ c ^ 2 := mul_pos hA (pow_pos (hξ c) _)
    have hb : A * ξ c ^ 2 * (B c 2 * (1 / 2 : ℝ) ^ M) < η / 2 := by
      rw [← mul_assoc]
      refine lt_of_le_of_lt ?_ (hM2 c)
      have hB : 0 ≤ B c 2 := by unfold B; positivity
      gcongr
    have he := (mul_le_mul_of_nonneg_left (hratio c 2 (by decide)) hp.le).trans_lt hb
    have ht : A * ξ c ^ 2 * (1 + ∑ i ∈ T c, a i) ^ (2 * 2) = A * Λ c ^ 2 := by
      rw [← h.target c, mul_pow, ← pow_mul, mul_assoc]
    rw [← abs_of_pos hp, ← abs_mul, mul_sub, ← mul_div_assoc, ht] at he
    linarith only [(abs_lt.mp he).2]
  have hfirst (c : κ) :
      |ξ c * coeffMass w d (deleteCoeff (T c) (powerCoeff d a)) / Z - Λ c| < η := by
    have he := (mul_le_mul_of_nonneg_left (hratio c 1 (by decide)) (hξ c).le).trans_lt
      (by rw [← mul_assoc]; exact hM1 c)
    unfold T at he
    rw [← abs_of_pos (hξ c), ← abs_mul, mul_sub, ← mul_div_assoc,
      Nat.mul_one, h.target c] at he
    exact he
  have hbasic (c : κ) :
      energy F * ξ c ^ 2 * coeffMass w d ((deleteCoeff (T c))^[2] (powerCoeff d a)) / Z <
        4 * Λ c ^ 2 + η :=
    (hsecond c (energy F) hE (by linarith)).trans (by linarith [hcut c])
  let t : Tuned ξ Λ η := ⟨ρ,τ,F,N,M,G,b,d,a,hρ,hτ,by linarith,hpair,hc,hs,h0,hd0,hv,hE,h,
    coeffMass_powerCoeff_pos hw d a,hfirst,hbasic⟩
  refine ⟨t, (mul_lt_mul_of_pos_left h.budget (by norm_num : (0 : ℝ) < 2)).trans hsmall, ?_⟩
  intro c
  exact (hsecond c 3.9989 (by norm_num) (by linarith)).trans_le
    (by linarith [sq_nonneg (Λ c)])

end PrimeGapChains
