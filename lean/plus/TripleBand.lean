import TripleSieve
import ChenProfileBand

open Finset Function Filter Real
open scoped Classical
noncomputable section
namespace PrimeGapChains

def triples (X : ℝ) := (chenBand X).powersetCard 3

def tripleCount (X : ℝ) (n : ℕ) : ℝ :=
  ((triples X).filter fun S => (∏ p ∈ S, p) ∣ n).card

def tripleDensity (X : ℝ) : ℝ :=
  ∑ S ∈ triples X, ((∏ p ∈ S, p : ℕ) : ℝ)⁻¹

theorem tripleDensity_nonneg (X : ℝ) : 0 ≤ tripleDensity X :=
  sum_nonneg fun _ _ => by positivity

namespace TripleSieve

variable (T : TripleSieve)

def restrictedSquare {κ J : Type*} [Fintype J] [DecidableEq J]
    (color : J → κ) (B : κ → Finset ℕ) (G : J → ℝ → ℝ)
    (d : J → ℕ) (c : (J → ℕ) → ℝ) (k : κ) (X : ℝ) (z : ℕ) : ℝ :=
  ∑ w ∈ Fintype.piFinset (fun _ : Bool => B k) with Injective w,
    T.sieveSum X z (w false) (w true) ^ 2 *
      slotWeight color (fun j => B j \ univ.image w) G d c X z ^ 2 * tripleCount X (z + w true)

private theorem rough_channel {X : ℝ} {z a : ℕ} {G : ℝ → ℝ} {ρ : ℝ}
    (hx : 1 < X) (hz : 0 < z)
    (ha : ∀ p ∈ (z+a).primeFactors, X ^ (0.16129 : ℝ) ≤ (p : ℝ))
    (hv : ∀ t, ρ ≤ t → G t = 0) (hr : ρ ≤ 0.16) (h0 : G 0 = 1) :
    channelSum X G z a = 1 := by
  have hza : z + a ≠ 0 := by omega
  unfold channelSum
  rw [sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _,hza⟩)]
  · simp [h0]
  intro d hd hne
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
  have hp' := ha p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.mem_divisors.mp hd).1, hza⟩)
  have hle := hp'.trans (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) hpd))
  have hl := log_le_log (rpow_pos_of_pos (zero_lt_one.trans hx) _) hle
  rw [log_rpow (zero_lt_one.trans hx)] at hl
  have ht : ρ ≤ log d / log X :=
    hr.trans ((show (0.16 : ℝ) ≤ 0.16129 by norm_num).trans ((le_div_iff₀ (log_pos hx)).mpr hl))
  rw [hv _ ht, mul_zero]

theorem sieveSum_eq_one {X : ℝ} {z a b : ℕ} (hx : 1 < X) (hz : 0 < z)
    (ha : ∀ p ∈ (z+a).primeFactors, X ^ (0.16129 : ℝ) ≤ (p : ℝ))
    (hb : ∀ p ∈ (z+b).primeFactors, X ^ (0.16129 : ℝ) ≤ (p : ℝ)) :
    T.sieveSum X z a b = 1 := by
  refine Eq.trans (sum_congr rfl fun i _ => ?_) T.sum_c
  rw [rough_channel hx hz ha (T.Gu i) (T.u_le i) (T.G0 i),
    rough_channel hx hz hb (T.Fv i) (T.v_le i) (T.F0 i),mul_one,mul_one]

end TripleSieve
end PrimeGapChains
