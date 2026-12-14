import AnalyticNumberTheory.SieveMethods.CombinatorialSieve
import Mathlib.Data.Nat.GCD.BigOperators

open Finset AnalyticNumberTheory.SieveMethods
noncomputable section
namespace PrimeGapChains

def siftPrimes (w z : ℝ) : Finset ℕ :=
  (primeFinsetLT z).filter (fun p => w < p)

def siftModulus (w z : ℝ) : ℕ := ∏ p ∈ siftPrimes w z, p

def siftEuler (w z : ℝ) : ℝ := ∏ p ∈ siftPrimes w z, (1 - 1 / ((p : ℝ) - 1))

variable {w z : ℝ} {p : ℕ}

theorem mem_siftPrimes : p ∈ siftPrimes w z ↔ p.Prime ∧ w < p ∧ (p : ℝ) < z := by
  simp only [siftPrimes, mem_filter, mem_primeFinsetLT_iff]
  tauto

theorem siftModulus_squarefree (w z : ℝ) : Squarefree (siftModulus w z) := by
  unfold siftModulus
  apply squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (mem_siftPrimes.mp hp).1
      (mem_siftPrimes.mp hq).1).mpr hpq)
  · exact fun _ hp => (mem_siftPrimes.mp hp).1.prime.squarefree

theorem siftModulus_primeFactors (w z : ℝ) :
    (siftModulus w z).primeFactors = siftPrimes w z :=
  Nat.primeFactors_prod fun _ hp => (mem_siftPrimes.mp hp).1

theorem siftPrimes_coprime_two (hw : 2 ≤ w) (hp : p ∈ siftPrimes w z) : p.Coprime 2 := by
  obtain ⟨hp, hl, _⟩ := mem_siftPrimes.mp hp
  apply (Nat.coprime_primes hp Nat.prime_two).mpr
  exact (show 2 < p by exact_mod_cast hw.trans_lt hl).ne'

theorem siftModulus_coprime_two (hw : 2 ≤ w) (z : ℝ) : (siftModulus w z).Coprime 2 :=
  Nat.coprime_prod_left_iff.mpr fun _ hp => siftPrimes_coprime_two hw hp

theorem siftEuler_pos (hw : 2 ≤ w) (z : ℝ) : 0 < siftEuler w z := by
  refine prod_pos fun p hp => sub_pos.mpr ?_
  have h : 2 < (p : ℝ) := hw.trans_lt (mem_siftPrimes.mp hp).2.1
  exact (div_lt_one (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)

end PrimeGapChains
