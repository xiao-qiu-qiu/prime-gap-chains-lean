import SlotWeight
import RegionCount
import Channel

open Finset Function
open scoped Classical ContDiff
noncomputable section
namespace PrimeGapChains

abbrev TripleIndex := Option (Fin 80)

set_option maxRecDepth 4000
/-- Finite sum of rectangular cutoffs. Distinct summands are orthogonal in
their first derivative coordinate on the positive half-line. -/
structure TripleSieve where
  G : TripleIndex → ℝ → ℝ
  F : TripleIndex → ℝ → ℝ
  u : TripleIndex → ℝ
  v : TripleIndex → ℝ
  c : TripleIndex → ℝ
  G0 : ∀ i, G i 0 = 1
  F0 : ∀ i, F i 0 = 1
  Gu : ∀ i t, u i ≤ t → G i t = 0
  Fv : ∀ i t, v i ≤ t → F i t = 0
  u_le : ∀ i, u i ≤ 0.16
  v_le : ∀ i, v i ≤ 0.16
  u_pos : ∀ i, 0 < u i
  v_pos : ∀ i, 0 < v i
  c_nonneg : ∀ i, 0 ≤ c i
  uv : ∀ i, u i + v i ≤ 0.233
  sum_c : ∑ i, c i = 1
  Gsmooth : ∀ i, ContDiff ℝ ∞ (G i)
  Fsmooth : ∀ i, ContDiff ℝ ∞ (F i)
  Gcompact : ∀ i, HasCompactSupport (G i)
  Fcompact : ∀ i, HasCompactSupport (F i)
  Gflat : ∀ i, deriv (G i) 0 = 0
  Fflat : ∀ i, deriv (F i) 0 = 0
  orth : ∀ i j, i ≠ j → ∀ t, 0 < t → deriv (G i) t * deriv (G j) t = 0
  bound : (∑ i, c i ^ 2 * energy (G i) * energy (F i)) < 46

namespace TripleSieve

variable (T : TripleSieve)

def mass : ℝ := ∑ i, T.c i ^ 2 * energy (T.G i) * energy (T.F i)

theorem mass_lt : T.mass < 46 := T.bound

def sieveSum (X : ℝ) (z a b : ℕ) : ℝ :=
  ∑ i, T.c i * channelSum X (T.G i) z a * channelSum X (T.F i) z b

def square {κ J : Type*} [Fintype J] [DecidableEq J]
    (color : J → κ) (B : κ → Finset ℕ) (G : J → ℝ → ℝ)
    (d : J → ℕ) (c : (J → ℕ) → ℝ) (k : κ) (X : ℝ) (z : ℕ) : ℝ :=
  ∑ w ∈ Fintype.piFinset (fun _ : Bool => B k) with Injective w,
    T.sieveSum X z (w false) (w true) ^ 2 *
      slotWeight color (fun j => B j \ univ.image w) G d c X z ^ 2

end TripleSieve
end PrimeGapChains
