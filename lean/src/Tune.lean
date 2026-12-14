import RegionalBudget
import DeletionMass
import SmoothChannel

/-! Simultaneous parameter selection for the basic mixed-moment weight. -/

open Finset Filter Real
open scoped ContDiff Topology
noncomputable section

namespace PrimeGapChains

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ξ Λ : κ → ℝ} {η : ℝ}

structure Tuned (ξ Λ : κ → ℝ) (η : ℝ) where
  ρ : ℝ
  τ : ℝ
  F : ℝ → ℝ
  N : ℕ
  M : ℕ
  G : κ × Fin N → ℝ → ℝ
  b : κ × Fin N → ℝ
  d : κ × Fin N → ℕ
  a : κ × Fin N → ℝ
  rho_pos : 0 < ρ
  tau_pos : 0 < τ
  mass_budget : 4 * τ < 1
  pair_budget : 2 * τ + 2 * ρ < 1 / 2
  compact : HasCompactSupport F
  smooth : ContDiff ℝ ∞ F
  at_zero : F 0 = 1
  deriv_zero : deriv F 0 = 0
  vanish : ∀ t, ρ ≤ t → F t = 0
  energy_pos : 0 < energy F
  regional : RegionalBudget ξ Λ τ M G b d a
  Z_pos : 0 < coeffMass (fun i => ξ i.1 * energy (G i)) d (powerCoeff d a)
  first : ∀ c, |ξ c * coeffMass (fun i => ξ i.1 * energy (G i)) d
      (deleteCoeff (univ.filter fun i => i.1 = c) (powerCoeff d a)) /
      coeffMass (fun i => ξ i.1 * energy (G i)) d (powerCoeff d a) - Λ c| < η
  second : ∀ c, energy F * ξ c ^ 2 * coeffMass (fun i => ξ i.1 * energy (G i)) d
      ((deleteCoeff (univ.filter fun i => i.1 = c))^[2] (powerCoeff d a)) /
      coeffMass (fun i => ξ i.1 * energy (G i)) d (powerCoeff d a) < 4 * Λ c ^ 2 + η

def Tuned.w (t : Tuned ξ Λ η) (i : κ × Fin t.N) := ξ i.1 * energy (t.G i)

def Tuned.Z (t : Tuned ξ Λ η) := coeffMass t.w t.d (powerCoeff t.d t.a)

def Tuned.T (t : Tuned ξ Λ η) (c : κ) := univ.filter fun i : κ × Fin t.N => i.1 = c

omit [DecidableEq κ] in
private theorem exists_tuned_cutoff (Λ : κ → ℝ) (hη : 0 < η) :
    ∃ ρ τ : ℝ, ∃ F : ℝ → ℝ, 0 < ρ ∧ 0 < τ ∧ 4 * τ < 1 ∧ 2 * τ + 2 * ρ < 1 / 2 ∧
      HasCompactSupport F ∧ ContDiff ℝ ∞ F ∧ F 0 = 1 ∧ deriv F 0 = 0 ∧
      (∀ t, ρ ≤ t → F t = 0) ∧ 0 < energy F ∧
      ∀ c, energy F * Λ c ^ 2 < 4 * Λ c ^ 2 + η / 2 := by
  let B := (∑ c, Λ c ^ 2) + 1
  have hB : 0 < B := by unfold B; positivity
  let δ := η / (4 * B)
  have hδ : 0 < δ := by unfold δ; positivity
  let ρ := 1 / (4 + δ)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hr : ρ < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  let τ := (1 / 4 - ρ) / 2
  obtain ⟨F, hc, hs, h0, hv, hd, hp, he⟩ :=
    exists_smooth_channel (a := 0) le_rfl hρ hδ
  refine ⟨ρ, τ, F, hρ, by unfold τ; linarith, by unfold τ; linarith, by unfold τ; linarith,
    hc, hs, h0, hd 0 le_rfl (.inl le_rfl), hv, hp, ?_⟩
  intro c
  have he' : energy F < 4 + δ + δ := by simpa [energy, ρ] using he
  have hb : Λ c ^ 2 < B := lt_add_of_le_of_pos
    (single_le_sum (fun i _ => sq_nonneg (Λ i)) (mem_univ c)) zero_lt_one
  have heq : δ * B = η / 4 := by unfold δ; field_simp
  linarith [mul_le_mul_of_nonneg_right he'.le (sq_nonneg (Λ c)), mul_lt_mul_of_pos_left hb hδ]

private theorem eventually_geometric_small (A : ℝ) (hη : 0 < η) :
    ∀ᶠ M : ℕ in atTop, A * (1 / 2 : ℝ) ^ M < η := by
  have ht : Tendsto (fun M : ℕ => A * (1 / 2 : ℝ) ^ M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).const_mul A
  exact ht.eventually (gt_mem_nhds hη)

theorem exists_tuned (hξ : ∀ c, 0 < ξ c) (hΛ : ∀ c, 0 ≤ Λ c) (hη : 0 < η) :
    Nonempty (Tuned ξ Λ η) := by
  obtain ⟨ρ, τ, F, hρ, hτ, hmass, hpair, hc, hs, h0, hd0, hv, hE, hcut⟩ :=
    exists_tuned_cutoff Λ hη
  obtain ⟨N, hN⟩ := (eventually_regional_budget hξ hΛ hτ).exists
  let B (c : κ) (q : ℕ) := 2 * (1 + |√(Λ c / ξ c) - 1|) ^ (2 * q) *
    (Fintype.card (κ × Fin N) : ℝ)
  have h1 := eventually_all.mpr fun c : κ => eventually_geometric_small (ξ c * B c 1) hη
  have h2 := eventually_all.mpr fun c : κ =>
    eventually_geometric_small (energy F * ξ c ^ 2 * B c 2) (half_pos hη)
  obtain ⟨M, hM1, hM2⟩ := (h1.and h2).exists
  obtain ⟨G, b, d, a, h⟩ := hN M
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
  refine ⟨⟨ρ, τ, F, N, M, G, b, d, a, hρ, hτ, hmass, hpair, hc, hs, h0, hd0, hv, hE, h,
    coeffMass_powerCoeff_pos hw d a, ?_, ?_⟩⟩
  · intro c
    have he := (mul_le_mul_of_nonneg_left (hratio c 1 (by decide)) (hξ c).le).trans_lt
      (by rw [← mul_assoc]; exact hM1 c)
    unfold T at he
    rw [← abs_of_pos (hξ c), ← abs_mul, mul_sub, ← mul_div_assoc,
      Nat.mul_one, h.target c] at he
    exact he
  · intro c
    have hp : 0 < energy F * ξ c ^ 2 := mul_pos hE (pow_pos (hξ c) _)
    have he := (mul_le_mul_of_nonneg_left (hratio c 2 (by decide)) hp.le).trans_lt
      (by rw [← mul_assoc]; exact hM2 c)
    have ht : energy F * ξ c ^ 2 * (1 + ∑ i ∈ T c, a i) ^ (2 * 2) = energy F * Λ c ^ 2 := by
      rw [← h.target c, mul_pow, ← pow_mul, mul_assoc]
    rw [← abs_of_pos hp, ← abs_mul, mul_sub, ← mul_div_assoc, ht] at he
    exact (sub_lt_iff_lt_add.mp (abs_lt.mp he).2).trans (by linarith [hcut c])

end PrimeGapChains
