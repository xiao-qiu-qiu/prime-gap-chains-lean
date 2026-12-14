import MixedMoment
import PatternSplit

open Filter Finset MeasureTheory Real
open scoped Classical ContDiff Topology
noncomputable section
namespace PrimeGapChains
open PatternSplit

/-- The scale is always `log X`. Each region is allowed a bounded number of intervals. -/
structure Regions {κ : Type*} (B : ℝ → κ → Finset ℕ) (ξ : κ → ℝ) : Prop where
  pos : ∀ c, 0 < ξ c
  size : ∀ c, Tendsto (fun X => ((B X c).card : ℝ) / log X) atTop (𝓝 (ξ c))
  disjoint : ∀ᶠ X : ℝ in atTop, Pairwise (fun c d => Disjoint (B X c) (B X d))
  bounded : ∃ H : ℝ, 0 ≤ H ∧ ∀ c, ∀ᶠ X : ℝ in atTop, ∀ a ∈ B X c, (a : ℝ) ≤ H * log X
  intervals : ∃ m : ℕ, ∀ c, ∀ᶠ X : ℝ in atTop, ∃ (J : Finset ℕ) (a b : ℕ → ℕ),
    B X c = J.biUnion (fun k => Ico (a k) (b k)) ∧ J.card ≤ m

variable {I ι κ : Type*} [Fintype I] [Fintype ι] [DecidableEq ι] [Fintype κ]
  {B : ℝ → κ → Finset ℕ} {ξ : κ → ℝ}

def patternValue (ξ : κ → ℝ) (color : I → κ) (j : ι → I)
    (Φ : SchwartzMap (Frequency ι) ℂ) (p : Setoid I) : ℝ :=
  poleConstant Φ (fun i => (label p (j i)).val) * ∏ y : Labels p, ξ (color (repr p y))

omit [DecidableEq ι] in
theorem enumerate_pattern {j : ι → I} {m : Option I}
    (hcover : ∀ x, (∃ i, j i = x) ∨ x ∈ m) {p : Setoid I}
    (hfresh : ∀ x ∈ m, ∀ i, ¬p.r (j i) x)
    {v : Labels p → ℕ} (hv : Function.Injective v) :
    EnumeratesShifts v (v ∘ label p ∘ j) (m.map (v ∘ label p)) := by
  refine ⟨hv, ?_, ?_⟩
  · intro y hy i he
    obtain ⟨x,hx,rfl⟩ := Option.mem_map.mp hy
    exact hfresh x hx i ((label_eq_iff p).mp (hv he))
  ext y
  simp only [mem_image, mem_univ, true_and, mem_union, Option.mem_toFinset, Option.mem_map]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := label_surjective p z
    rcases hcover x with ⟨i,rfl⟩ | hx
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨x,hx,rfl⟩
  · rintro (⟨i,rfl⟩ | ⟨x,_,rfl⟩)
    · exact ⟨label p (j i),rfl⟩
    · exact ⟨label p x,rfl⟩

theorem tendsto_mixed_pattern (hB : Regions B ξ) (color : I → κ)
    (j : ι → I) (m : Option I) (hcover : ∀ x, (∃ i, j i = x) ∨ x ∈ m)
    {s : ℝ} (hs : s < 1) (hmark : ∀ x ∈ m, s < 1/2)
    {F : (ι → ℝ) → ℝ} (hf : simplexSupport s F) (hc : HasCompactSupport F)
    (hd : ContDiff ℝ ∞ F) (Φ : SchwartzMap (Frequency ι) ℂ)
    (hΦ : ∀ x, (F x : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x))
    (p : Setoid I) (hfresh : ∀ x ∈ m, ∀ i, ¬p.r (j i) x) :
    Tendsto (fun X => ∑ v ∈ Fintype.piFinset ((B X ∘ color) ∘ repr p)
      with Function.Injective v,
        mixedAverage X F ((v ∘ label p) ∘ j) (m.map (v ∘ label p)))
      atTop (𝓝 (patternValue ξ color j Φ p)) := by
  obtain ⟨H,hH,hb⟩ := hB.bounded
  obtain ⟨k,hI⟩ := hB.intervals
  refine tendsto_colored_pattern_average (B := B) (color ∘ repr p) tendsto_log_atTop
    hB.pos hB.size hI hb ?_
  intro ε hε
  filter_upwards [mixed_moment hH hs hf hc hd Φ hΦ hε, eventually_all.mpr hb] with X hX hbound
  intro v hv hi
  have hv' (y : Labels p) : (v y : ℝ) ≤ H * log X :=
    hbound _ _ (Fintype.mem_piFinset.mp hv y)
  have hp : poleConstant Φ ((v ∘ label p) ∘ j) =
      poleConstant Φ (fun i => (label p (j i)).val) :=
    poleConstant_congr Φ fun _ _ => hi.eq_iff.trans Fin.val_injective.eq_iff.symm
  rw [← hp]
  refine (hX _ _ ?_ (fun i => hv' (label p (j i))) ?_ v
    (enumerate_pattern hcover hfresh hi)).le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Option.mem_map.mp hy
    exact hmark x hx
  · intro y hy
    obtain ⟨x,_,rfl⟩ := Option.mem_map.mp hy
    exact hv' (label p x)

theorem tendsto_mixed_patterns (hB : Regions B ξ) (color : I → κ)
    (j : ι → I) (m : Option I) (hcover : ∀ x, (∃ i, j i = x) ∨ x ∈ m)
    {s : ℝ} (hs : s < 1) (hmark : ∀ x ∈ m, s < 1/2)
    {F : (ι → ℝ) → ℝ} (hf : simplexSupport s F) (hc : HasCompactSupport F)
    (hd : ContDiff ℝ ∞ F) (Φ : SchwartzMap (Frequency ι) ℂ)
    (hΦ : ∀ x, (F x : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x))
    (P : Setoid I → Prop) (hfresh : ∀ p, P p → ∀ x ∈ m, ∀ i, ¬p.r (j i) x) :
    Tendsto (fun X => ∑ a ∈ Fintype.piFinset (B X ∘ color) with P (Setoid.ker a),
        mixedAverage X F (a ∘ j) (m.map a))
      atTop (𝓝 (∑ p : Setoid I with P p ∧ Preserves color p, patternValue ξ color j Φ p)) := by
  have ht := tendsto_finsetSum (univ.filter (fun p => P p ∧ Preserves color p))
    (fun p hp => tendsto_mixed_pattern hB color j m hcover hs hmark hf hc hd Φ hΦ p
      (hfresh p (mem_filter.mp hp).2.1))
  apply ht.congr'
  filter_upwards [hB.disjoint] with X hX
  exact (colored_sum_patterns_filter hX color
    (fun a => mixedAverage X F (a ∘ j) (m.map a)) P).symm

end PrimeGapChains
