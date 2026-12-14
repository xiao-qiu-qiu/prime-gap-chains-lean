import LocalFactors
import ZetaPole
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-! The Euler product for B and the power of the scale contributed by its poles. -/

open Finset

namespace PrimeGapChains.LocalFactors

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- One nonempty fiber gives one inverse power of the scale. -/
theorem fiber_zeta_exponent {Γ : Finset ι} (hΓ : Γ.Nonempty) :
    ∑ S ∈ parts Γ, (-1 : ℤ) ^ S.card = -1 := fiber_sign_sum hΓ

theorem zeta_exponent (Γ : Finset ι) (b : ι → α) :
    ∑ S ∈ admissible Γ b ∅, (-1 : ℤ) ^ S.card = -((Γ.image b).card : ℤ) := by
  simpa using admissible_sign_sum (R := ℤ) Γ b ∅

private theorem signed_euler {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    HasProd (fun p : Nat.Primes => (1 - (p.val : ℂ) ^ (-z) / p.val) ^ (-((-1 : ℤ) ^ n)))
      (riemannZeta (1 + z) ^ ((-1 : ℤ) ^ n)) := by
  have hs : 1 < ((1 : ℂ) + z).re := by simpa using hz
  have he (p : Nat.Primes) : (p.val : ℂ) ^ (-(1 + z)) = (p.val : ℂ) ^ (-z) / p.val := by
    have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    rw [show -(1 + z) = -z - 1 by ring, Complex.cpow_sub _ _ hp, Complex.cpow_one]
  have h := riemannZeta_eulerProduct_hasProd hs
  simp only [he] at h
  rcases neg_one_pow_eq_or ℤ n with hpos | hneg
  · simpa only [hpos, zpow_one, zpow_neg] using h
  · simpa only [hneg, neg_neg, zpow_one, zpow_neg, inv_inv] using
      h.inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)

omit [DecidableEq ι] in
private theorem subset_re_pos {Γ S : Finset ι} {z : ι → ℂ}
    (hz : ∀ i ∈ Γ, 0 < (z i).re) (hn : S.Nonempty) (hs : S ⊆ Γ) :
    0 < (∑ i ∈ S, z i).re := by
  rw [Complex.re_sum]
  exact sum_pos (fun i hi => hz i (hs hi)) hn

theorem B_hasProd (Γ : Finset ι) (b : ι → α) (z : ι → ℂ) (hz : ∀ i ∈ Γ, 0 < (z i).re) :
    HasProd (fun p : Nat.Primes => B p.val Γ b (weight p.val z))
      (∏ S ∈ admissible Γ b ∅, riemannZeta (1 + ∑ i ∈ S, z i) ^ ((-1 : ℤ) ^ S.card)) := by
  unfold B weight
  apply hasProd_prod
  intro S hS
  obtain ⟨hn, hs, _⟩ := mem_admissible.mp hS
  exact signed_euler (subset_re_pos hz hn hs) S.card

/-- Scale all arguments by L. Each occupied fiber contributes exactly `L⁻¹`. -/
theorem B_extract {C ρ : ℝ} (h : ZetaPoleBounds C ρ) (hC : 0 < C)
    (Γ : Finset ι) (b : ι → α) (w : ι → ℂ) {L : ℂ} (hL : L ≠ 0)
    (hw : ∀ i ∈ Γ, 0 < (w i / L).re)
    (hr : ∀ S ∈ admissible Γ b ∅, ‖(∑ i ∈ S, w i) / L‖ < ρ)
    (hs : C * ∑ S ∈ admissible Γ b ∅, ‖(∑ i ∈ S, w i) / L‖ ≤ 1 / 2) :
    ∃ E : ℂ, ‖E‖ ≤ 2 * (C * ∑ S ∈ admissible Γ b ∅, ‖(∑ i ∈ S, w i) / L‖) ∧
      HasProd (fun p : Nat.Primes => B p.val Γ b (weight p.val (fun i => w i / L)))
        (L ^ (-((Γ.image b).card : ℤ)) * (1 + E) *
          ∏ S ∈ admissible Γ b ∅, (∑ i ∈ S, w i) ^ (-((-1 : ℤ) ^ S.card))) := by
  have hsum (S : Finset ι) : (∑ i ∈ S, w i / L) = (∑ i ∈ S, w i) / L := by
    simp only [div_eq_mul_inv, sum_mul]
  have hne (S : Finset ι) (hS : S ∈ admissible Γ b ∅) : (∑ i ∈ S, w i) ≠ 0 := by
    obtain ⟨hn, hsub, _⟩ := mem_admissible.mp hS
    have hp := subset_re_pos (z := fun i => w i / L) hw hn hsub
    intro he
    simp [hsum, he] at hp
  obtain ⟨E, hE, he⟩ := h.extract hC (admissible Γ b ∅) (fun S => ∑ i ∈ S, w i)
    (fun S => (-1 : ℤ) ^ S.card) hL (fun _ _ => neg_one_pow_eq_or ℤ _)
    (fun S hS => ⟨hne S hS, hr S hS⟩) hs
  refine ⟨E, hE, ?_⟩
  have hprod := B_hasProd Γ b (fun i => w i / L) hw
  simp only [hsum, he, zeta_exponent] at hprod
  exact hprod

end PrimeGapChains.LocalFactors
