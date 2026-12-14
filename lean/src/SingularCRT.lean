import SingularMean
import Mathlib.Data.ZMod.QuotientRing

open Finset
noncomputable section
namespace PrimeGapChains

variable (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (s : ℕ)

def period (P : Finset ℕ) := ∏ p : P, p.val

include hP in
theorem period_ne : period P ≠ 0 := prod_ne_zero_iff.mpr fun p _ => (hP p p.property).ne_zero

def residueEquiv (hP : ∀ p ∈ P, Nat.Prime p) : ZMod (period P) ≃ (∀ p : P, Fin p.val) := by
  have hc : Pairwise (fun p q : P => Nat.Coprime p.val q.val) := fun i j hij =>
    (Nat.coprime_primes (hP i i.property) (hP j j.property)).mpr (fun he => hij (Subtype.ext he))
  letI : ∀ p : P, NeZero p.val := fun p => ⟨(hP p p.property).ne_zero⟩
  exact (ZMod.prodEquivPi (fun p : P => p.val) hc).toEquiv.trans
    (Equiv.piCongrRight fun p => (ZMod.finEquiv p.val).symm.toEquiv)

private theorem coord_val (n : ℕ) [NeZero n] (a : ZMod n) :
    ((ZMod.finEquiv n).symm a).val = a.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

theorem residueEquiv_natCast (a : ℕ) (p : P) :
    (residueEquiv P hP (a : ZMod (period P)) p).val = a % p.val := by
  let inst : ∀ p : P, NeZero p.val := fun p => ⟨(hP p p.property).ne_zero⟩
  have hc : Pairwise (fun p q : P => Nat.Coprime p.val q.val) := fun i j hij =>
    (Nat.coprime_primes (hP i i.property) (hP j j.property)).mpr (fun he => hij (Subtype.ext he))
  change ((ZMod.finEquiv p.val).symm
    (ZMod.prodEquivPi (fun p : P => p.val) hc (a : ZMod (∏ p : P, p.val)) p)).val = _
  rw [coord_val, map_natCast, Pi.natCast_apply, ZMod.val_natCast]

def tupleEquiv (hP : ∀ p ∈ P, Nat.Prime p) (s : ℕ) :
    (Fin s → ZMod (period P)) ≃ CRTTuples P s :=
  (Equiv.piCongrRight (fun _ : Fin s => residueEquiv P hP)).trans
    (Equiv.piComm fun (_ : Fin s) (p : P) => Fin p.val)

theorem singular_period_mean [NeZero (period P)] :
    (∑ a : Fin s → ZMod (period P), truncatedSingular (tupleEquiv P hP s a)) /
      (period P : ℝ)^s = 1 := by
  rw [Equiv.sum_comp (tupleEquiv P hP s) truncatedSingular]
  have he := truncatedSingular_mean P hP s
  rw [← Fintype.card_congr (tupleEquiv P hP s), Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Nat.cast_pow] at he
  exact he

end PrimeGapChains
