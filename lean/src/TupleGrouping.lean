import Congruences
import WeightedBV

open Finset Filter Real
open scoped Classical
namespace PrimeGapChains

variable {ι : Type*} [Fintype ι]

theorem group_tuples (D : Finset (ι → ℕ)) (Q : Finset ℕ)
    (hsq : ∀ d ∈ D, ∀ i, Squarefree (d i)) (hq : ∀ d ∈ D, univ.lcm d ∈ Q)
    (E : (ι → ℕ) → ℝ) (F : ℕ → ℝ) (hF : ∀ q ∈ Q, 0 ≤ F q)
    (hE : ∀ d ∈ D, E d ≤ F (univ.lcm d)) :
    ∑ d ∈ D, E d ≤ ∑ q ∈ Q, ((2 ^ Fintype.card ι : ℕ) : ℝ) ^ q.primeFactors.card * F q := by
  rw [← sum_fiberwise_of_maps_to hq E]
  refine sum_le_sum fun q hmem => ?_
  let T := D.filter fun d => univ.lcm d = q
  have hc := tuple_multiplicity_le T q (fun d hd => hsq d (mem_filter.mp hd).1)
    (fun _ hd => (mem_filter.mp hd).2)
  calc
    _ ≤ ∑ _d ∈ T, F q := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd',he⟩ := mem_filter.mp hd
      exact (hE d hd').trans_eq (congrArg F he)
    _ = (T.card : ℝ) * F q := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hF q hmem)

theorem worst_residues {X : ℝ} (D : Finset (ι → ℕ)) (E : (ι → ℕ) → ℝ) (u : ℝ)
    (h : ∀ d ∈ D, ∃ r : ℕ, r.Coprime (univ.lcm d) ∧ E d ≤ apError X (univ.lcm d) r + u) :
    ∃ a : ℕ → ℕ, (∀ q, (a q).Coprime q) ∧
      ∀ d ∈ D, E d ≤ apError X (univ.lcm d) (a (univ.lcm d)) + u := by
  have select (q : ℕ) : ∃ b : ℕ, b.Coprime q ∧
      ∀ d ∈ D, univ.lcm d = q → E d ≤ apError X q b + u := by
    let T := D.filter fun d => univ.lcm d = q
    by_cases ht : T.Nonempty
    · obtain ⟨d,hd,hmax⟩ := exists_max_image T E ht
      obtain ⟨hd',he⟩ := mem_filter.mp hd
      have hr := h d hd'
      rw [he] at hr
      obtain ⟨b,hb,hle⟩ := hr
      exact ⟨b,hb,fun e hm heq => (hmax e (mem_filter.mpr ⟨hm,heq⟩)).trans hle⟩
    · exact ⟨1,Nat.coprime_one_left _,fun d hd he => (ht ⟨d,mem_filter.mpr ⟨hd,he⟩⟩).elim⟩
  choose a ha he using select
  exact ⟨a,ha,fun d hd => he _ d hd rfl⟩

theorem reuse_budget (B : ℕ) {X s : ℝ} (hx : 1 < X) (hs : s ≤ 1) :
    ∑ q ∈ Icc 1 ⌊X ^ s⌋₊, (B : ℝ) ^ q.primeFactors.card ≤ X ^ s * (1 + log X)^B := by
  have hpos := zero_lt_one.trans hx
  have hle : X ^ s ≤ X := by simpa using rpow_le_rpow_of_exponent_le hx.le hs
  have sub : Icc 1 ⌊X ^ s⌋₊ ⊆ Icc 1 ⌊X⌋₊ := Icc_subset_Icc le_rfl (Nat.floor_mono hle)
  have hn : 0 < (⌊X⌋₊ : ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hx.le)
  calc
    _ ≤ ∑ q ∈ Icc 1 ⌊X ^ s⌋₊, X ^ s * ((B : ℝ) ^ q.primeFactors.card / q) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
      have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq₁
      rw [← mul_div_assoc, le_div_iff₀ hq₀, mul_comm]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hq₂).trans (Nat.floor_le (by positivity)))
        (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (reciprocal_log_bound B sub).trans ?_
      exact pow_le_pow_left₀ (by positivity) (add_le_add_right
        (log_le_log hn (Nat.floor_le hpos.le)) _) _

theorem absorb_reuse (A B : ℕ) {s : ℝ} (hs : s < 1) :
    ∀ᶠ X : ℝ in atTop, (log X)^2 / X *
      (∑ q ∈ Icc 1 ⌊X ^ s⌋₊, (B : ℝ) ^ q.primeFactors.card) ≤ 2^B / log X ^ A := by
  have ho := (isLittleO_log_rpow_rpow_atTop ((A+B+2 : ℕ) : ℝ) (sub_pos.mpr hs)).bound zero_lt_one
  filter_upwards [ho, eventually_gt_atTop 1, tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X h hx hl
  have hx₀ := zero_lt_one.trans hx
  have hl₀ := log_pos hx
  rw [rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    one_mul, rpow_sub hx₀, rpow_one] at h
  have hw := (reuse_budget B hx hs.le).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show 1 + log X ≤ 2 * log X by linarith) B) (by positivity))
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (log X)^2 / X)).trans ?_
  rw [mul_pow, div_mul_eq_mul_div, div_le_div_iff₀ hx₀ (by positivity)]
  rw [pow_add, pow_add] at h
  convert mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : 0 < X ^ s)).mp h)
    (by positivity : 0 ≤ (2 : ℝ)^B) using 1; ring

theorem supported_lcm {X s : ℝ} {D : Finset (ι → ℕ)}
    (hsq : ∀ d ∈ D, ∀ i, Squarefree (d i))
    (hsupp : ∀ d ∈ D, ((∏ i, d i : ℕ) : ℝ) ≤ X ^ s) :
    ∀ d ∈ D, univ.lcm d ∈ Icc 1 ⌊X ^ s⌋₊ := by
  intro d hd
  have h := fun i (_ : i ∈ univ) => hsq d hd i
  exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (tuple_lcm_squarefree h).ne_zero,
    (tuple_lcm_le_prod fun i _ => Nat.pos_of_ne_zero (hsq d hd i).ne_zero).trans
      (Nat.le_floor (hsupp d hd))⟩

end PrimeGapChains
