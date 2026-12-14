import Tune
import MarkedLimit
import MarkedPointwise
import FourthMoment
import MomentTransfer

open Finset Filter Function
open scoped Classical Topology
noncomputable section
namespace PrimeGapChains
open SlotPattern

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ξ Λ : κ → ℝ} {η : ℝ}
    {B : ℝ → κ → Finset ℕ}

namespace Tuned

variable (t : Tuned ξ Λ η)

def weight (B : ℝ → κ → Finset ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  slotWeight Prod.fst (B X) t.G t.d (powerCoeff t.d t.a) X n ^ 2 / t.Z

theorem nonneg (B : ℝ → κ → Finset ℕ) (X : ℝ) (n : ℕ) : 0 ≤ t.weight B X n :=
  div_nonneg (sq_nonneg _) t.Z_pos.le

theorem tensor : TensorData t.G t.b :=
  ⟨t.regional.smooth,t.regional.compact,t.regional.vanish,t.regional.deriv_zero⟩

theorem channels_small (hB : Regions B ξ) (i : κ × Fin t.N) (x : ℝ)
    (hx : 1 ≤ x) : t.G i x = 0 := by
  have hd := t.regional.degree i
  have hξ := (hB.pos i.1).le
  have hpos := mul_nonneg (sq_nonneg (t.a i)) (mul_nonneg hξ (t.regional.energy_pos i).le)
  have hi : 1 ≤ (t.d i : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) t.M]
  have hb := single_le_sum (f := fun j => (t.d j : ℝ) * t.b j)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (t.regional.b_pos j).le) (mem_univ i)
  exact t.regional.vanish i x ((le_mul_of_one_le_left (t.regional.b_pos i).le hi).trans
    (hb.trans (t.regional.budget.le.trans (by linarith [t.mass_budget]))))

theorem fourth (hB : Regions B ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, dyadicMean X (fun n => t.weight B X n ^ 2) ≤ C := by
  have hd : 4 * (∑ i, (t.d i : ℝ) * t.b i) < 1 := by
    linarith [t.mass_budget, t.regional.budget]
  obtain ⟨C,hC,h⟩ := slotWeight_fourth_bound Prod.fst hB t.tensor t.regional.b_pos hd
    (powerCoeff t.d t.a)
  have hz : 0 < t.Z := t.Z_pos
  refine ⟨C / t.Z ^ 2, by positivity, ?_⟩
  filter_upwards [h] with X hx
  simp only [dyadicMean,weight, div_pow, ← pow_mul, ← sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hx (sq_nonneg _)

theorem marked {A P : Type} [Fintype A] [Fintype P] [DecidableEq P]
    (hB : Regions B ξ) (aux : A → κ) (e : P → A) (m : Option A)
    (he : Injective e) (hcover : ∀ a, (∃ y, e y = a) ∨ a ∈ m)
    (hfresh : ∀ a ∈ m, ∀ y, e y ≠ a) (hP : Fintype.card P ≤ 1)
    (c : (κ × Fin t.N → ℕ) → ℝ) :
    Tendsto (fun X => dyadicMean X (markedSquare Prod.fst (B X) t.G t.d c aux e m t.F X) / t.Z)
      atTop (𝓝 (coeffMass t.w t.d c * extraMoment P aux ξ t.F / t.Z)) := by
  have hs : 2 * (∑ i, (t.d i : ℝ) * t.b i) + 2 * Fintype.card P * t.ρ < 1/2 := by
    have hle : (Fintype.card P : ℝ) ≤ 1 := by exact_mod_cast hP
    linarith [mul_le_mul_of_nonneg_right hle t.rho_pos.le, t.regional.budget,t.pair_budget]
  exact (tendsto_markedSquare hB aux e m he hcover hfresh t.tensor t.regional.b_pos
    t.regional.disjoint t.smooth t.compact t.vanish t.deriv_zero hs c).div_const _

theorem mass (hB : Regions B ξ) :
    Tendsto (fun X => dyadicMean X (t.weight B X)) atTop (𝓝 1) := by
  have ht := t.marked hB (Empty.elim : Empty → κ) (Empty.elim : Empty → Empty) none
    (fun {x} => isEmptyElim x) (fun x => isEmptyElim x)
    (fun x => isEmptyElim x) (by simp) (powerCoeff t.d t.a)
  have hz : t.Z ≠ 0 := t.Z_pos.ne'
  have he : extraMoment Empty (Empty.elim : Empty → κ) ξ t.F = 1 := by simp [extraMoment]
  rw [he,mul_one,show coeffMass t.w t.d (powerCoeff t.d t.a) = t.Z from rfl,div_self hz] at ht
  apply ht.congr'
  filter_upwards with X
  simp only [dyadicMean, weight, markedSquare_empty, ← sum_div, ← mul_div_assoc]

theorem first_moment (hB : Regions B ξ) (k : κ) :
    ∃ u : ℝ, |u - Λ k| < η ∧
      Tendsto (fun X => dyadicMean X (fun n => t.weight B X n * regionCount (B X) k n))
        atTop (𝓝 u) := by
  let c := powerCoeff t.d t.a
  have hc : ∀ i ∉ degreeBox t.d, c i = 0 := fun _ h => ite_eq_right h
  have ht := t.marked hB (fun _ : Unit => k) (Empty.elim : Empty → Unit) (some ())
    (fun {x} => isEmptyElim x) (fun x => .inr (by cases x; rfl))
    (fun _ _ x => isEmptyElim x) (by simp) (deleteCoeff (t.T k) c)
  have he : extraMoment Empty (fun _ : Unit => k) ξ t.F = ξ k := by simp [extraMoment]
  rw [he,mul_comm _ (ξ k)] at ht
  refine ⟨_, t.first k, ht.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 1,hB.disjoint] with X hx hd
  unfold dyadicMean
  rw [mul_div_assoc, sum_div]
  refine congrArg (fun y : ℝ => 1 / X * y) (sum_congr rfl fun n hn => ?_)
  have hn' := (Nat.floor_lt (zero_lt_one.trans hx).le).mp (mem_Ioc.mp hn).1
  rw [show markedSquare Prod.fst (B X) t.G t.d (deleteCoeff (t.T k) c)
        (fun _ : Unit => k) (Empty.elim : Empty → Unit) (some ()) t.F X n = _ from
      markedSquare_single Prod.fst k t.F hd hx hn' t.regional.at_zero (t.channels_small hB) hc]
  exact (div_mul_eq_mul_div _ _ _).symm

theorem second_moment (hB : Regions B ξ) (k : κ) :
    ∃ v : ℝ, v < 4 * Λ k ^ 2 + η ∧ ∀ᶠ X : ℝ in atTop,
      dyadicMean X (fun n => t.weight B X n * regionCount (B X) k n *
        ((regionCount (B X) k n : ℝ) - 1)) ≤ v := by
  let c := powerCoeff t.d t.a
  have hc : ∀ i ∉ degreeBox t.d, c i = 0 := fun _ h => ite_eq_right h
  have ht := t.marked hB (fun _ : Bool => k) (fun _ : Unit => true) (some false)
    (fun {_ _} _ => Subsingleton.elim _ _) (by
      rintro (_|_)
      · exact .inr rfl
      · exact .inl ⟨(),rfl⟩)
    (by intro a ha; obtain rfl : false = a := Option.mem_some_iff.mp ha; simp)
    (by simp) ((deleteCoeff (t.T k))^[2] c)
  have he : extraMoment Unit (fun _ : Bool => k) ξ t.F = energy t.F * ξ k ^ 2 := by
    simp [extraMoment,mul_comm]
  rw [he,mul_comm _ (energy t.F * ξ k ^ 2)] at ht
  obtain ⟨v,hv,hv'⟩ := exists_between (t.second k)
  refine ⟨v,hv',?_⟩
  filter_upwards [eventually_gt_atTop 1,hB.disjoint,ht.eventually (ge_mem_nhds hv)]
    with X hx hd hle
  apply le_trans _ hle
  unfold dyadicMean
  rw [mul_div_assoc, sum_div]
  apply mul_le_mul_of_nonneg_left _ (by have := zero_lt_one.trans hx; positivity)
  refine sum_le_sum fun n hn => ?_
  have hn' := (Nat.floor_lt (zero_lt_one.trans hx).le).mp (mem_Ioc.mp hn).1
  rw [weight,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_markedSquare_double Prod.fst k hd hx hn'
    t.regional.at_zero (t.channels_small hB) hc t.at_zero
      (fun x h => t.vanish x (by linarith [t.pair_budget,t.tau_pos]))) t.Z_pos.le

end Tuned

theorem weighted_counts {K : ℕ} {β : Fin K → ℝ} {ε : ℝ}
    (V : WindowLayout β ε) : WeightedCounts V := by
  intro Λ hΛ η hη
  obtain ⟨B,ξ,hB,hlist⟩ := V.exists_regions
  let L := fun k : Option (Fin K) => Option.elim k (0 : ℝ) Λ
  have hL : ∀ k, 0 ≤ L k := by
    rintro (_|i)
    · exact le_rfl
    · exact (hΛ i).le
  obtain ⟨t⟩ := exists_tuned hB.pos hL hη
  exact moment_transfer V B hlist Λ hη (t.weight B) (t.nonneg B)
    (t.mass hB) (t.fourth hB) (t.first_moment hB) (fun i => t.second_moment hB (some i))

end PrimeGapChains
