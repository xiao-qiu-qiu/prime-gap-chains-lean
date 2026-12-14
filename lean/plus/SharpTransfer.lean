import SharpThreshold
import SharpTune

open Finset Filter
open scoped Classical BigOperators
namespace PrimeGapChains

theorem sharp_weighted_counts_of_pair (hpair : SharpPairBound)
    {K : ℕ} {β : Fin K → ℝ} {ε : ℝ} (V : WindowLayout β ε) : SharpWeightedCounts V := by
  intro Λ hΛ η hη
  obtain ⟨B,ξ,hB,hlist⟩ := V.exists_regions
  let L := fun c : Option (Fin K) => Option.elim c (0 : ℝ) Λ
  have hL : ∀ c, 0 ≤ L c := by
    rintro (_|i)
    · exact le_rfl
    · exact (hΛ i).le
  obtain ⟨t,hsmall,hsecond⟩ := exists_sharp_tuned hB.pos hL hη
  obtain ⟨C,hC,hfourth⟩ := t.fourth hB
  have hmass := (tendsto_expect_of_dyadicMean (t.mass hB)).eventually
    (gt_mem_nhds (show (1 : ℝ) < 1 + η by linarith))
  have hs := eventually_expect_le_of_dyadicMean (f := fun X n => t.weight B X n ^ 2)
    (show C < C + 1 by linarith) hfourth
  have hfirst (c : Option (Fin K)) : ∀ᶠ X : ℝ in atTop,
      |(𝔼 n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, t.weight B X n * regionCount (B X) c n) - L c| ≤ η := by
    obtain ⟨u,hu,hlim⟩ := t.first_moment hB c
    have ht := tendsto_expect_of_dyadicMean
      (f := fun X n => t.weight B X n * regionCount (B X) c n) hlim
    exact (((ht.sub_const (L c)).abs).eventually (gt_mem_nhds hu)).mono fun _ hx => hx.le
  have hfac (i : Fin K) : ∀ᶠ X : ℝ in atTop,
      (𝔼 n ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊, t.weight B X n * regionCount (B X) (some i) n *
        ((regionCount (B X) (some i) n : ℝ) - 1)) ≤ 3.999 * Λ i ^ 2 + η := by
    have hbound := hpair hB t hsmall (some i) (η / 2) (half_pos hη)
    refine eventually_expect_le_of_dyadicMean (f := fun X n =>
      t.weight B X n * regionCount (B X) (some i) n *
        ((regionCount (B X) (some i) n : ℝ) - 1)) ?_ hbound
    have h := hsecond (some i)
    rw [show L (some i) = Λ i from rfl] at h
    linarith only [h]
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [hlist, hmass, hs, eventually_all.mpr hfirst, eventually_all.mpr hfac]
    with X hl hm hw hf hfact
  choose w hlisting hcount hbad using hl
  refine ⟨t.weight B X, w, regionCount (B X) none, fun n _ => hlisting n, fun n _ => hbad n, ?_⟩
  have he : (fun i n => (w n).count i) = (fun i n => regionCount (B X) (some i) n) :=
    funext fun i => funext fun n => hcount n i
  rw [he]
  refine ⟨fun n _ => t.nonneg B X n, hm.le, hw, ?_, fun i => hf (some i), hfact⟩
  simpa [L] using (abs_le.mp (hf none)).2

end PrimeGapChains
