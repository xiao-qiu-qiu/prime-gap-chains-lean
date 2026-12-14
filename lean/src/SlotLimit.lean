import SlotPattern
import PoissonBox

open Finset Filter Function MeasureTheory
open scoped Classical Topology
noncomputable section
namespace PrimeGapChains.SlotPattern
open PatternSplit

variable {J κ A P : Type*} [Fintype J] [Fintype A] [Fintype P]
  {n k : J → ℕ} {p : Setoid (Slot n ⊕ Slot k)} {e : P → A}

theorem matching_lengths (color : J → κ) (ξ : κ → ℝ) (hp : SlotMatching p) :
    (∏ y : Labels p, ξ (colors n k color (repr p y))) = ∏ i : Slot n, ξ (color i.1) := by
  apply label_prod _ _ (matching_good color hp).2 Sum.inl hp.left
  rintro (i|j)
  · exact ⟨i,p.refl' _⟩
  · exact hp.toLeft j

def baseMoment (n : J → ℕ) (color : J → κ) (ξ : κ → ℝ) (G : J → ℝ → ℝ) :=
  ∏ i : Slot n, ξ (color i.1) * energy (G i.1)

def extraMoment (P : Type*) [Fintype P] (aux : A → κ) (ξ : κ → ℝ) (F : ℝ → ℝ) :=
  (∏ x, ξ (aux x)) * energy F ^ Fintype.card P

variable [DecidableEq J] [DecidableEq P]
  {G : J → ℝ → ℝ} {F : ℝ → ℝ} {ρ : Coords n k P → ℝ}
  {Φ : SchwartzMap (Frequency (Coords n k P)) ℂ}
  {color : J → κ}

theorem pattern_eval (ξ : κ → ℝ) (aux : A → κ)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ t, 0 < t → deriv (G i) t * deriv (G j) t = 0)
    (he : Injective e) (hp : separate p) (hc : Preserves (colors n k color) p)
    (ht : TensorData (tests n k P G F) ρ)
    (hf : ∀ x, (tensorWeight (tests n k P G F) x : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x)) :
    patternValue ξ (Sum.elim (colors n k color) aux) (source n k e) Φ (extend A p) =
      if SlotMatching p then baseMoment n color ξ G * extraMoment P aux ξ F else 0 := by
  unfold patternValue
  rw [extend_label_prod p _ _ _ hc]
  change poleConstant Φ (tags p e) * _ = _
  split
  next h =>
    rw [pole_of_matching he h ht hf, matching_lengths color ξ h,
      baseMoment, extraMoment, prod_mul_distrib]
    ring
  next h =>
    have hz := not_ne_iff.mp (mt (matching_of_nonzero horth he hp hc ht hf) h)
    rw [hz,zero_mul]

theorem total_pattern_value (ξ : κ → ℝ) (aux : A → κ)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ t, 0 < t → deriv (G i) t * deriv (G j) t = 0)
    (he : Injective e) (ht : TensorData (tests n k P G F) ρ)
    (hf : ∀ x, (tensorWeight (tests n k P G F) x : ℂ) = ∫ u, Φ u * kernel u (WithLp.toLp 2 x)) :
    (∑ q : Setoid (Indices n k A) with (Fresh q ∧ separate (base q)) ∧
        Preserves (Sum.elim (colors n k color) aux) q,
      patternValue ξ (Sum.elim (colors n k color) aux) (source n k e) Φ q) =
    (if n = k then (∏ j, ((n j).factorial : ℝ)) *
      (baseMoment n color ξ G * extraMoment P aux ξ F) else 0) := by
  rw [sum_fresh separate (colors n k color) aux]
  have hsum (p : Setoid (Slot n ⊕ Slot k))
      (hp : p ∈ univ.filter (fun p => separate p ∧ Preserves (colors n k color) p)) :=
    pattern_eval ξ aux horth he (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2 ht hf
  rw [sum_congr rfl hsum]
  rw [← sum_filter,filter_filter]
  have hcongr : (univ.filter fun p : Setoid (Slot n ⊕ Slot k) =>
      (separate p ∧ Preserves (colors n k color) p) ∧ SlotMatching p) =
      univ.filter SlotMatching := by
    ext p
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨And.right, fun h => ⟨matching_good color h,h⟩⟩
  rw [hcongr, sum_const, nsmul_eq_mul, card_slotMatching]
  split <;> simp [Nat.cast_prod]

omit [DecidableEq J] [DecidableEq P] in
theorem baseMoment_div (n : J → ℕ) (color : J → κ) (ξ : κ → ℝ) (G : J → ℝ → ℝ) :
    baseMoment n color ξ G / (∏ j, ((n j).factorial : ℝ)) =
      boxMass (fun i => ξ (color i) * energy (G i)) n := by
  simp [baseMoment, Fintype.prod_sigma, boxMass, poissonMass, prod_div_distrib]

variable {B : ℝ → κ → Finset ℕ} [Fintype κ]

theorem tendsto_slots (ξ : κ → ℝ) (hB : Regions B ξ) (aux : A → κ)
    (m : Option A) (he : Injective e) (hcover : ∀ a, (∃ y, e y = a) ∨ a ∈ m)
    (hfresh : ∀ a ∈ m, ∀ y, e y ≠ a)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ t, 0 < t → deriv (G i) t * deriv (G j) t = 0)
    (ht : TensorData (tests n k P G F) ρ) (hs : ∑ i, ρ i < 1)
    (hmark : ∀ a ∈ m, ∑ i, ρ i < 1/2) :
    Tendsto (fun X => (∑ a ∈ Fintype.piFinset (B X ∘ Sum.elim (colors n k color) aux)
        with Fresh (Setoid.ker a) ∧ separate (base (Setoid.ker a)),
        tensorAverage X (tests n k P G F) (a ∘ source n k e) ((m.map Sum.inr).map a)) /
        ((∏ j, ((n j).factorial : ℝ)) * ∏ j, ((k j).factorial : ℝ)))
      atTop (𝓝 (if n = k then boxMass (fun i => ξ (color i) * energy (G i)) n *
        extraMoment P aux ξ F else 0)) := by
  have hc : ∀ x, (∃ i, source n k e i = x) ∨ x ∈ m.map Sum.inr := by
    rintro ((i|j)|a)
    · exact .inl ⟨.inl (.inl i),rfl⟩
    · exact .inl ⟨.inr (.inl j),rfl⟩
    · rcases hcover a with ⟨y,rfl⟩ | ha
      · exact .inl ⟨.inl (.inr y),rfl⟩
      · exact .inr (Option.mem_map_of_mem _ ha)
  have hm : ∀ x ∈ m.map (Sum.inr : A → Indices n k A), ∑ i, ρ i < 1/2 := by
    intro x hx
    obtain ⟨a,ha,_⟩ := Option.mem_map.mp hx
    exact hmark a ha
  have ha (q : Setoid (Indices n k A)) (hq : Fresh q ∧ separate (base q)) :
      ∀ x ∈ m.map Sum.inr, ∀ i, ¬q.r (source n k e i) x := by
    intro x hx i h
    obtain ⟨a,hmem,rfl⟩ := Option.mem_map.mp hx
    rcases i with (i|y)|(j|y)
    · exact hq.1.1 (.inl i) _ h
    · exact hfresh a hmem y (hq.1.2 _ _ h)
    · exact hq.1.1 (.inr j) _ h
    · exact hfresh a hmem y (hq.1.2 _ _ h)
  obtain ⟨Φ,hΦ,hlim⟩ := tendsto_tensor_patterns hB (Sum.elim (colors n k color) aux)
    (source n k e) (m.map Sum.inr) hc ht hs hm _ ha
  have hd := hlim.div_const ((∏ j, ((n j).factorial : ℝ)) * ∏ j, ((k j).factorial : ℝ))
  convert hd using 2
  · apply congrArg (fun v : ℝ => v / ((∏ j, ((n j).factorial : ℝ)) *
      ∏ j, ((k j).factorial : ℝ)))
    apply sum_congr _ (fun _ _ => rfl)
    ext a
    simp only [mem_filter, Fintype.mem_piFinset]
  have heq := total_pattern_value ξ aux horth he ht hΦ
  refine Eq.trans ?_ (congrArg (fun v : ℝ => v / ((∏ j, ((n j).factorial : ℝ)) *
    ∏ j, ((k j).factorial : ℝ))) (heq.symm.trans ?_))
  swap
  ·
    apply sum_congr _ (fun _ _ => rfl)
    ext q
    simp only [mem_filter]
  by_cases hnk : n = k
  · subst k
    rw [ite_eq_left rfl, ite_eq_left rfl, ← baseMoment_div]
    have hn : (∏ j, ((n j).factorial : ℝ)) ≠ 0 := by positivity
    field_simp
  · simp [hnk]

end PrimeGapChains.SlotPattern
