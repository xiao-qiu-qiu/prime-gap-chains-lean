import Windows
import Word

/-! Relate the finite label word to a complete enumeration of primes in the windows. -/

namespace PrimeGapChains.WindowLayout

variable {K k : ℕ} {β : Fin K → ℝ} {ε X : ℝ} {m : ℕ} {w : List (Fin K)}

/-- Enumerate all primes in the union of the windows, with one label per prime. -/
structure Listing (W : WindowLayout β ε) (X : ℝ) (m : ℕ) (w : List (Fin K)) : Prop where
  witnesses : ∃ p : Fin w.length → ℕ, StrictMono p ∧
    (∀ t, Nat.Prime (p t) ∧ W.Mem X m (p t) (w.get t)) ∧
    (∀ q : ℕ, Nat.Prime q → ∀ i, W.Mem X m q i → ∃ t, p t = q)

variable {W : WindowLayout β ε}

theorem Listing.pairwise (hl : W.Listing X m w) (hX : 1 < X) : w.Pairwise (· ≤ ·) := by
  obtain ⟨p, hp, hmem, _⟩ := hl.witnesses
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  exact W.label_mono hX (hmem ⟨i, hi⟩).2 (hmem ⟨j, hj⟩).2
    (Nat.cast_le.mpr (hp (Fin.mk_lt_mk.mpr hij)).le)

theorem Listing.detected (hl : W.Listing X m w) (hX : 1 < X) (hc : HasChain k w)
    (hbad : ∀ q : ℕ, W.Bad X m q → ¬ Nat.Prime q) : W.Detected k X m := by
  obtain ⟨u, v, z, rfl, hv, hnodup⟩ := hc
  obtain ⟨p, hp, hmem, hfull⟩ := hl.witnesses
  have hlisting := W.primeListing_of_no_bad hp (fun t => ⟨(hmem t).1, _, (hmem t).2⟩) hfull hbad
  have ha : u.length + k < (u ++ v ++ z).length := by simp only [List.length_append]; omega
  let f (j : Fin (k + 1)) := v.get ⟨j.val, by omega⟩
  apply W.detected_of_injective hX hlisting ha f
  · intro i j hij
    exact Fin.ext (congrArg (@Fin.val v.length) (hnodup.injective_get hij))
  · intro j
    have hj := (hmem ⟨u.length + j.val, by omega⟩).2
    simp only [List.get_eq_getElem] at hj
    rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (Nat.le_add_right u.length j.val)] at hj
    simpa only [Nat.add_sub_cancel_left, f, List.get_eq_getElem] using hj

end PrimeGapChains.WindowLayout
