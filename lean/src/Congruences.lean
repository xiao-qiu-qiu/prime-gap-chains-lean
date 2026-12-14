import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Squarefree

/-!
# Congruences in the expanded divisor sums

For a squarefree tuple, each prime dividing the lcm contributes a single
congruence, possibly shared by several coordinates. The empty tuple has
modulus one. The mark is the shift of the actual prime in the mixed moment.
-/

open Finset

namespace PrimeGapChains

variable {ι : Type*} {s : Finset ι} {d b : ι → ℕ} {a m n : ℕ}

def DivisorSystem (s : Finset ι) (d b : ι → ℕ) (m : ℕ) : Prop :=
  ∀ i ∈ s, d i ∣ m + b i

def ShiftCompatible (s : Finset ι) (d b : ι → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ i ∈ s, p ∣ d i → ∀ j ∈ s, p ∣ d j → b i ≡ b j [MOD p]

def MarkCompatible (s : Finset ι) (d b : ι → ℕ) (a : ℕ) : Prop :=
  ShiftCompatible s d b ∧ ∀ p : ℕ, p.Prime → ∀ i ∈ s, p ∣ d i → ¬a ≡ b i [MOD p]

theorem tuple_lcm_dvd_prod (s : Finset ι) (d : ι → ℕ) : s.lcm d ∣ ∏ i ∈ s, d i :=
  lcm_dvd fun _ hi => dvd_prod_of_mem d hi

theorem tuple_lcm_le_prod (hd : ∀ i ∈ s, 0 < d i) : s.lcm d ≤ ∏ i ∈ s, d i :=
  Nat.le_of_dvd (prod_pos hd) (tuple_lcm_dvd_prod s d)

theorem tuple_lcm_squarefree (hd : ∀ i ∈ s, Squarefree (d i)) : Squarefree (s.lcm d) := by
  have hq : s.lcm d ≠ 0 := lcm_ne_zero_iff.mpr fun i hi => (hd i hi).ne_zero
  have heq : (∏ p ∈ (s.lcm d).primeFactors, p) = s.lcm d := by
    refine Nat.dvd_antisymm (Nat.prod_primeFactors_dvd _) (lcm_dvd ?_)
    intro i hi
    rw [← Nat.prod_primeFactors_of_squarefree (hd i hi)]
    exact prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (dvd_lcm hi) hq)
  exact heq ▸ Nat.squarefree_prod_primeFactors (s.lcm d)

theorem prime_dvd_tuple_lcm_iff {p : ℕ} (hp : p.Prime) :
    p ∣ s.lcm d ↔ ∃ i ∈ s, p ∣ d i := by
  constructor
  · intro h
    exact (hp.prime.dvd_finsetProd_iff d).mp (h.trans (tuple_lcm_dvd_prod s d))
  · rintro ⟨i, hi, h⟩
    exact h.trans (dvd_lcm hi)

theorem DivisorSystem.modEq (hm : DivisorSystem s d b m) (hn : DivisorSystem s d b n) :
    m ≡ n [MOD s.lcm d] := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Nat.modEq_one (a := m) (b := n))
  | @insert i s _ ih =>
    rw [lcm_insert]
    apply Nat.mod_lcm
    · exact Nat.ModEq.add_right_cancel' (b i)
        ((hm i (mem_insert_self i s)).modEq_zero_nat.trans
          (hn i (mem_insert_self i s)).modEq_zero_nat.symm)
    · exact ih (fun j hj => hm j (mem_insert_of_mem hj)) (fun j hj => hn j (mem_insert_of_mem hj))

/-- Once a solution is known, the entire solution set is one residue class,
even for arbitrary non-squarefree moduli. -/
theorem DivisorSystem.iff_modEq (hn : DivisorSystem s d b n) :
    DivisorSystem s d b m ↔ m ≡ n [MOD s.lcm d] := by
  refine ⟨fun hm => hm.modEq hn, ?_⟩
  intro h i hi
  exact ((h.add_right (b i)).dvd_iff (dvd_lcm hi)).mpr (hn i hi)

theorem divisorSystem_empty_or_class (s : Finset ι) (d b : ι → ℕ) :
    (∀ m, ¬DivisorSystem s d b m) ∨
    ∃ r, ∀ m, DivisorSystem s d b m ↔ m ≡ r [MOD s.lcm d] := by
  by_cases h : ∃ m, DivisorSystem s d b m
  · obtain ⟨r, hr⟩ := h
    exact Or.inr ⟨r, fun _ => hr.iff_modEq⟩
  · exact Or.inl (not_exists.mp h)

theorem DivisorSystem.compatible (hm : DivisorSystem s d b m) : ShiftCompatible s d b := by
  intro p _ i hi hpi j hj hpj
  exact Nat.ModEq.add_left_cancel' m ((hpi.trans (hm i hi)).modEq_zero_nat.trans
    (hpj.trans (hm j hj)).modEq_zero_nat.symm)

private theorem squarefree_dvd_of_local {u v : ℕ} (hu : Squarefree u)
    (h : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ v) : u ∣ v := by
  by_cases hv : v = 0
  · exact hv ▸ dvd_zero _
  have hsub : u.primeFactors ⊆ v.primeFactors := by
    intro p hp
    obtain ⟨hp, hpu, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp, h p hp hpu, hv⟩
  rw [← Nat.prod_primeFactors_of_squarefree hu]
  exact (Nat.prod_primeFactors_dvd_iff hv).mpr hsub

/-- A separate choice of one representative shift per prime suffices. -/
theorem ShiftCompatible.exists_solution (h : ShiftCompatible s d b)
    (hd : ∀ i ∈ s, Squarefree (d i)) : ∃ m, DivisorSystem s d b m := by
  classical
  let P := (s.lcm d).primeFactors
  have local_shift : ∀ p : ℕ, ∃ t : ℕ, p ∈ P → ∀ i ∈ s, p ∣ d i → t ≡ b i [MOD p] := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨hp, hq, _⟩ := Nat.mem_primeFactors.mp hp
      obtain ⟨j, hj, hpj⟩ := (prime_dvd_tuple_lcm_iff hp).mp hq
      exact ⟨b j, fun _ => h p hp j hj hpj⟩
    · exact ⟨0, fun hp' => (hp hp').elim⟩
  choose t ht using local_shift
  let r := fun p => p - t p % p
  have hprime : ∀ p ∈ P, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  obtain ⟨m, hm⟩ := Nat.chineseRemainderOfFinset r id P (fun p hp => (hprime p hp).ne_zero)
    (fun p hp q hq hpq => (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq)
  refine ⟨m, fun i hi => squarefree_dvd_of_local (hd i hi) ?_⟩
  intro p hp hpi
  have hpP : p ∈ P := Nat.mem_primeFactors.mpr
    ⟨hp, hpi.trans (dvd_lcm hi), (tuple_lcm_squarefree hd).ne_zero⟩
  have hres : r p + t p % p = p := Nat.sub_add_cancel (Nat.mod_lt _ hp.pos).le
  have ht' := ((Nat.mod_modEq (t p) p).trans (ht p hpP i hi hpi)).symm
  exact (((hm p hpP).add ht').dvd_iff (dvd_refl p)).mpr (by rw [hres])

theorem compatible_iff_unique_class (hd : ∀ i ∈ s, Squarefree (d i)) :
    ShiftCompatible s d b ↔ ∃! r, r < s.lcm d ∧
      ∀ m, DivisorSystem s d b m ↔ m ≡ r [MOD s.lcm d] := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.exists_solution hd
    have hr : DivisorSystem s d b (m % s.lcm d) := hm.iff_modEq.mpr (Nat.mod_modEq _ _)
    have hlt := Nat.mod_lt m (Nat.pos_of_ne_zero (tuple_lcm_squarefree hd).ne_zero)
    refine ⟨_, ⟨hlt, fun _ => hr.iff_modEq⟩, ?_⟩
    rintro r ⟨hrlt, he⟩
    exact (((he r).mpr Nat.ModEq.rfl).modEq hr).eq_of_lt_of_lt hrlt hlt
  · rintro ⟨r, ⟨_, he⟩, _⟩
    exact ((he r).mpr Nat.ModEq.rfl).compatible

/-- The local exclusions at the mark are exactly the condition that the
translated residue class be reduced modulo the lcm. -/
theorem DivisorSystem.markCompatible_iff (hm : DivisorSystem s d b m) :
    MarkCompatible s d b a ↔ (m + a).Coprime (s.lcm d) := by
  constructor
  · intro h
    apply Nat.coprime_of_dvd
    intro p hp hma hpq
    obtain ⟨i, hi, hpi⟩ := (prime_dvd_tuple_lcm_iff hp).mp hpq
    exact h.2 p hp i hi hpi (Nat.ModEq.add_left_cancel' m
      (hma.modEq_zero_nat.trans (hpi.trans (hm i hi)).modEq_zero_nat.symm))
  · intro hc
    refine ⟨hm.compatible, ?_⟩
    intro p hp i hi hpi he
    have hma := ((he.add_left m).dvd_iff (dvd_refl p)).mpr (hpi.trans (hm i hi))
    exact hp.coprime_iff_not_dvd.mp (hc.of_dvd_right (hpi.trans (dvd_lcm hi))).symm hma

theorem marked_iff_reduced_class (hd : ∀ i ∈ s, Squarefree (d i)) :
    MarkCompatible s d b a ↔ ∃ r, r < s.lcm d ∧ r.Coprime (s.lcm d) ∧
      ∀ m, DivisorSystem s d b m ↔ m + a ≡ r [MOD s.lcm d] := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.1.exists_solution hd
    have hr := Nat.mod_modEq (m + a) (s.lcm d)
    refine ⟨_, Nat.mod_lt (m + a) (Nat.pos_of_ne_zero (tuple_lcm_squarefree hd).ne_zero), ?_, ?_⟩
    · rw [Nat.coprime_iff_gcd_eq_one, hr.gcd_eq]
      exact hm.markCompatible_iff.mp h
    · intro n
      exact ⟨fun hn => ((hn.modEq hm).add_right a).trans hr.symm,
        fun he => hm.iff_modEq.mpr (Nat.ModEq.add_right_cancel' a (he.trans hr))⟩
  · rintro ⟨r, _, hc, he⟩
    let m := r + (s.lcm d - a % s.lcm d)
    have hq := Nat.pos_of_ne_zero (tuple_lcm_squarefree hd).ne_zero
    have hr : m + a ≡ r [MOD s.lcm d] := by
      apply ((Nat.mod_modEq a (s.lcm d)).symm.add_left m).trans
      dsimp [m]
      rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.mod_lt a hq).le]
      exact Nat.add_modEq_right
    apply ((he m).mpr hr).markCompatible_iff.mpr
    rw [Nat.coprime_iff_gcd_eq_one, hr.gcd_eq]
    exact hc

theorem DivisorSystem.markCompatible_of_prime (hm : DivisorSystem s d b m)
    (hq : s.lcm d ≠ 0) (hlt : s.lcm d < m + a) (hp : (m + a).Prime) :
    MarkCompatible s d b a :=
  hm.markCompatible_iff.mpr (Nat.coprime_of_lt_prime hq hlt hp)

theorem no_prime_of_incompatible (h : ¬MarkCompatible s d b a)
    (hq : s.lcm d ≠ 0) (hlt : s.lcm d < m + a) (hm : DivisorSystem s d b m) :
    ¬(m + a).Prime := fun hp => h (hm.markCompatible_of_prime hq hlt hp)

/-- At fixed lcm `q`, encode each squarefree coordinate by the subset of
`q.primeFactors` dividing it. This counts repeated primes across coordinates. -/
theorem tuple_multiplicity_le [Fintype ι] (D : Finset (ι → ℕ)) (q : ℕ)
    (hsq : ∀ d ∈ D, ∀ i, Squarefree (d i)) (hlcm : ∀ d ∈ D, univ.lcm d = q) :
    D.card ≤ (2 ^ Fintype.card ι) ^ q.primeFactors.card := by
  classical
  have hsub : ∀ d : D, ∀ i, (d.val i).primeFactors ⊆ q.primeFactors := by
    intro d i
    rw [← hlcm d.val d.property]
    exact Nat.primeFactors_mono (dvd_lcm (mem_univ i))
      (tuple_lcm_squarefree (fun j _ => hsq _ d.property j)).ne_zero
  let encode : D → ι → ↥q.primeFactors.powerset := fun d i =>
    ⟨(d.val i).primeFactors, mem_powerset.mpr (hsub d i)⟩
  have hinj : Function.Injective encode := by
    intro d e h
    apply Subtype.ext
    funext i
    have he : (d.val i).primeFactors = (e.val i).primeFactors :=
      congrArg Subtype.val (congrFun h i)
    exact (Nat.prod_primeFactors_of_squarefree (hsq _ d.property i)).symm.trans
      (by rw [he, Nat.prod_primeFactors_of_squarefree (hsq _ e.property i)])
  have hc := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, card_powerset, pow_right_comm] at hc
  exact hc

end PrimeGapChains
