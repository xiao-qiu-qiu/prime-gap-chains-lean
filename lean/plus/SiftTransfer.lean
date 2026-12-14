import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp

/-! Transfer ordinary sieve bounds to nonnegative real weights by replication. -/

open Filter Finset
open scoped Topology
noncomputable section
namespace PrimeGapChains

variable {Ω : Type*}

private theorem sieve_copies (s : Finset Ω) (f m : Ω → ℕ) {P : ℕ} (hP : 0 < P) :
    ∃ U : Finset ℕ, ∀ (Q : ℕ → Prop) [DecidablePred Q],
      (∀ x y, x ≡ y [MOD P] → (Q x ↔ Q y)) →
      (#{n ∈ U | Q n} : ℝ) = ∑ i ∈ s with Q (f i), (m i : ℝ) := by
  classical
  let T := s.sigma (fun i => range (m i))
  let e := Fintype.equivFin ↥T
  let a (v : ↥T) := f v.val.1 % P + P * (e v).val
  have ha (v : ↥T) : a v / P = (e v).val := by
    unfold a
    rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (Nat.mod_lt _ hP), zero_add]
  have hinj : Function.Injective a := by
    intro v w h
    apply e.injective
    apply Fin.ext
    rw [← ha, ← ha, h]
  refine ⟨T.attach.map ⟨a, hinj⟩, ?_⟩
  intro Q _ hQ
  have hmod (v : ↥T) : a v ≡ f v.val.1 [MOD P] := by simp [Nat.ModEq, a]
  calc
    _ = ∑ n ∈ T.attach.map ⟨a, hinj⟩, if Q n then (1 : ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ v ∈ T.attach, if Q (f v.val.1) then (1 : ℝ) else 0 := by
      rw [sum_map]
      exact sum_congr rfl fun v _ => if_congr (hQ _ _ (hmod v)) rfl rfl
    _ = _ := by
      rw [sum_attach T (fun v => if Q (f v.1) then (1 : ℝ) else 0), sum_sigma, sum_filter]
      exact sum_congr rfl fun i _ => by by_cases h : Q (f i) <;> simp [h]

/-- The main-term parameter `A` is independent of the total weight. The same
finite set of divisors and the same unit coefficient on the errors suffice. -/
theorem weighted_sieve_transfer {P : ℕ} (hP : 0 < P)
    {T : Finset ℕ} (hT : ∀ d ∈ T, d ∣ P) {g : ℕ → ℝ} {lo hi : ℝ}
    (h : ∀ U : Finset ℕ, ∀ a : ℝ, 0 ≤ a →
      let R := ∑ d ∈ T, |(#{n ∈ U | d ∣ n} : ℝ) - a * g d|
      let S := (#{n ∈ U | n.Coprime P} : ℝ)
      a * lo - R ≤ S ∧ S ≤ a * hi + R)
    (s : Finset Ω) (f : Ω → ℕ) (W : Ω → ℝ) (A : ℝ)
    (hW : ∀ i ∈ s, 0 ≤ W i) (hA : 0 ≤ A) :
    let R := ∑ d ∈ T, |(∑ i ∈ s with d ∣ f i, W i) - A * g d|
    let S := ∑ i ∈ s with (f i).Coprime P, W i
    A * lo - R ≤ S ∧ S ≤ A * hi + R := by
  intro R S
  let m (t : ℝ) (i : Ω) := ⌊W i * t⌋₊
  let w (t : ℝ) (i : Ω) := (m t i : ℝ) / t
  let err (t : ℝ) := ∑ d ∈ T, |(∑ i ∈ s with d ∣ f i, w t i) - A * g d|
  let val (t : ℝ) := ∑ i ∈ s with (f i).Coprime P, w t i
  have hsum (Q : Ω → Prop) [DecidablePred Q] :
      Tendsto (fun t => ∑ i ∈ s with Q i, w t i) atTop (𝓝 (∑ i ∈ s with Q i, W i)) :=
    tendsto_finsetSum _ fun i hi => tendsto_nat_floor_mul_div_atTop (hW i (mem_filter.mp hi).1)
  have he : Tendsto err atTop (𝓝 R) := tendsto_finsetSum _ fun d _ =>
    ((hsum (fun i => d ∣ f i)).sub_const (A * g d)).abs
  have hv : Tendsto val atTop (𝓝 S) := hsum (fun i => (f i).Coprime P)
  have hb : ∀ᶠ t in atTop, A * lo - err t ≤ val t ∧ val t ≤ A * hi + err t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    obtain ⟨U, hU⟩ := sieve_copies s f (m t) hP
    have hs : (#{n ∈ U | n.Coprime P} : ℝ) / t = val t := by
      rw [hU _ (fun _ _ h => by rw [Nat.coprime_iff_gcd_eq_one,
        Nat.coprime_iff_gcd_eq_one, h.gcd_eq]), sum_div]
    have hr : (∑ d ∈ T, |(#{n ∈ U | d ∣ n} : ℝ) - A * t * g d|) / t = err t := by
      rw [sum_div]
      refine sum_congr rfl fun d hd => ?_
      rw [hU _ (fun _ _ h => h.dvd_iff (hT d hd)), ← abs_of_pos ht, ← abs_div,
        abs_of_pos ht, sub_div, sum_div, show A * t * g d / t = A * g d by field_simp]
    obtain ⟨hl, hu⟩ := h U (A * t) (mul_nonneg hA ht.le)
    have hl' := div_le_div_of_nonneg_right hl ht.le
    have hu' := div_le_div_of_nonneg_right hu ht.le
    rw [sub_div, hs, hr, show A * t * lo / t = A * lo by field_simp] at hl'
    rw [add_div, hs, hr, show A * t * hi / t = A * hi by field_simp] at hu'
    exact ⟨hl', hu'⟩
  exact ⟨le_of_tendsto_of_tendsto (he.const_sub _) hv (hb.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hv (he.const_add _) (hb.mono fun _ h => h.2)⟩

end PrimeGapChains
