import TripleSieve
import SlotLimit

open Finset Filter Function MeasureTheory
open scoped Classical Topology
noncomputable section
namespace PrimeGapChains.TripleSieve
open PatternSplit SlotPattern

variable {J κ : Type*} {n k : J → ℕ}

def rectangle {D : Type*} (n k : J → ℕ) (G : J → D)
    (x y x' y' : D) : Coords n k Bool → D :=
  Sum.elim (Sum.elim (fun i => G i.1) (fun s => if s then y else x))
    (Sum.elim (fun i => G i.1) (fun s => if s then y' else x'))

def pairTests (T : TripleSieve) (n k : J → ℕ) (G : J → ℝ → ℝ) (r s : TripleIndex) :=
  rectangle n k G (T.G r) (T.F r) (T.G s) (T.F s)

variable (T : TripleSieve) {G : J → ℝ → ℝ} {b : J → ℝ} {color : J → κ}
  {r s : TripleIndex}

theorem pairData (hG : TensorData G b) :
    TensorData (T.pairTests n k G r s) (rectangle n k b (T.u r) (T.v r) (T.u s) (T.v s)) := by
  constructor
  · rintro ((i|(_|_))|(j|(_|_)))
    exacts [hG.smooth _, T.Gsmooth r, T.Fsmooth r, hG.smooth _, T.Gsmooth s, T.Fsmooth s]
  · rintro ((i|(_|_))|(j|(_|_)))
    exacts [hG.compact _, T.Gcompact r, T.Fcompact r, hG.compact _, T.Gcompact s, T.Fcompact s]
  · rintro ((i|(_|_))|(j|(_|_)))
    exacts [hG.vanish _, T.Gu r, T.Fv r, hG.vanish _, T.Gu s, T.Fv s]
  · rintro ((i|(_|_))|(j|(_|_)))
    exacts [hG.flat _, T.Gflat r, T.Fflat r, hG.flat _, T.Gflat s, T.Fflat s]

variable [Fintype J] [DecidableEq J] {p : Setoid (Slot n ⊕ Slot k)}
  {ρ : Coords n k Bool → ℝ} {Φ : SchwartzMap (Frequency (Coords n k Bool)) ℂ}

theorem matching_rectangle
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ t, 0 < t → deriv (G i) t * deriv (G j) t = 0)
    (hp : separate p) (hc : Preserves (colors n k color) p)
    (ht : TensorData (T.pairTests n k G r s) ρ)
    (hf : ∀ x, (tensorWeight (T.pairTests n k G r s) x : ℂ) =
      ∫ u, Φ u * kernel u (WithLp.toLp 2 x))
    (hn : poleConstant Φ (tags p (id : Bool → Bool)) ≠ 0) :
    SlotMatching p ∧ r = s := by
  obtain ⟨hl,hr,hcross⟩ := (two_lists injective_id hp).nonzero ht hf hn
  refine ⟨⟨hp.1,hp.2,?_,?_,?_⟩,?_⟩
  · intro i
    obtain ⟨j|j,hj⟩ := hl (.inl i)
    · exact ⟨j,(extend_left p _ _).mp ((tags_eq _ _).mp hj)⟩
    · exact (extend_ne p _ _ ((tags_eq _ _).mp hj)).elim
  · intro j
    obtain ⟨i|i,hi⟩ := hr (.inl j)
    · exact ⟨i,(extend_left p _ _).mp ((tags_eq _ _).mp hi)⟩
    · exact (extend_ne' p _ _ ((tags_eq _ _).mp hi)).elim
  · intro i j hij
    by_contra hne
    have htag : tags p (id : Bool → Bool) (.inl (.inl i)) = tags p id (.inr (.inl j)) :=
      (tags_eq _ _).mpr ((extend_left p _ _).mpr hij)
    exact hcross _ _ htag (crossEnergy_zero (horth _ _ (hc _ _ hij) hne))
  · by_contra hne
    exact hcross (.inr false) (.inr false) rfl (crossEnergy_zero (T.orth r s hne))

theorem diagonal_rectangle (hp : SlotMatching p)
    (ht : TensorData (T.pairTests n k G r r) ρ)
    (hf : ∀ x, (tensorWeight (T.pairTests n k G r r) x : ℂ) =
      ∫ u, Φ u * kernel u (WithLp.toLp 2 x)) :
    poleConstant Φ (tags p (id : Bool → Bool)) =
      (∏ i : Slot n, energy (G i.1)) * (energy (T.G r) * energy (T.F r)) := by
  let tag := tags p (id : Bool → Bool)
  have hl : ∀ i, ∃ j, tag (.inl i) = tag (.inr j) := by
    rintro (i|x)
    · obtain ⟨j,hj⟩ := hp.toRight i
      exact ⟨.inl j,(tags_eq _ _).mpr ((extend_left p _ _).mpr hj)⟩
    · exact ⟨.inr x,rfl⟩
  have hr : ∀ j, ∃ i, tag (.inl i) = tag (.inr j) := by
    rintro (j|x)
    · obtain ⟨i,hi⟩ := hp.toLeft j
      exact ⟨.inl i,(tags_eq _ _).mpr ((extend_left p _ _).mpr hi)⟩
    · exact ⟨.inr x,rfl⟩
  have hg : ∀ i j, tag (.inl i) = tag (.inr j) →
      T.pairTests n k G r r (.inl i) = T.pairTests n k G r r (.inr j) := by
    rintro (i|x) (j|y) h <;> unfold tag at h <;> rw [tags_eq] at h
    · exact congrArg G (hp.color i j ((extend_left p _ _).mp h))
    · exact (extend_ne p _ _ h).elim
    · exact (extend_ne' p _ _ h).elim
    · have hxy : x = y := (extend_right p _ _).mp h
      subst y
      rfl
  rw [(two_lists injective_id ⟨hp.left,hp.right⟩).value ht hf hl hr hg, Fintype.prod_sum_type]
  simp [pairTests, rectangle, mul_comm]

def pairMass (ξ : κ → ℝ) (a : κ) (r s : TripleIndex) : ℝ :=
  if r = s then ξ a ^ 2 * (energy (T.G r) * energy (T.F r)) else 0

theorem rectangle_sum (ξ : κ → ℝ) (a : κ)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ t, 0 < t → deriv (G i) t * deriv (G j) t = 0)
    (ht : TensorData (T.pairTests n k G r s) ρ)
    (hf : ∀ x, (tensorWeight (T.pairTests n k G r s) x : ℂ) =
      ∫ u, Φ u * kernel u (WithLp.toLp 2 x)) :
    (∑ q : Setoid (Indices n k Bool) with (Fresh q ∧ separate (base q)) ∧
        Preserves (Sum.elim (colors n k color) (fun _ => a)) q,
      patternValue ξ (Sum.elim (colors n k color) (fun _ => a)) (source n k id) Φ q) =
    (if n = k then (∏ j, ((n j).factorial : ℝ)) *
      (baseMoment n color ξ G * T.pairMass ξ a r s) else 0) := by
  rw [sum_fresh separate (colors n k color) (fun _ => a)]
  have hsum (p : Setoid (Slot n ⊕ Slot k))
      (hp : p ∈ univ.filter (fun p => separate p ∧ Preserves (colors n k color) p)) :
      patternValue ξ (Sum.elim (colors n k color) (fun _ => a)) (source n k id) Φ (extend Bool p) =
        if SlotMatching p then baseMoment n color ξ G * T.pairMass ξ a r s else 0 := by
    obtain ⟨hs,hc⟩ := (mem_filter.mp hp).2
    unfold patternValue
    rw [extend_label_prod p _ _ _ hc]
    change poleConstant Φ (tags p (id : Bool → Bool)) * _ = _
    have he := T.matching_rectangle horth hs hc ht hf
    by_cases hm : SlotMatching p
    · rw [ite_eq_left hm, pairMass]
      by_cases hrs : r = s
      · subst s
        rw [ite_eq_left rfl, T.diagonal_rectangle hm ht hf, matching_lengths color ξ hm,
          baseMoment, prod_mul_distrib, Fintype.prod_bool]
        ring
      · rw [ite_eq_right hrs, not_ne_iff.mp (fun h => hrs (he h).2), zero_mul, mul_zero]
    · rw [ite_eq_right hm, not_ne_iff.mp (fun h => hm (he h).1), zero_mul]
  rw [sum_congr rfl hsum, ← sum_filter, filter_filter]
  have hcongr : (univ.filter fun p : Setoid (Slot n ⊕ Slot k) =>
      (separate p ∧ Preserves (colors n k color) p) ∧ SlotMatching p) =
      univ.filter SlotMatching := by
    ext p
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨And.right, fun h => ⟨matching_good color h,h⟩⟩
  rw [hcongr, sum_const, nsmul_eq_mul, card_slotMatching]
  split <;> simp [Nat.cast_prod]

theorem tendsto_rectangles [Fintype κ] {B : ℝ → κ → Finset ℕ} {ξ : κ → ℝ}
    (hB : Regions B ξ) (a : κ)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ t, 0 < t → deriv (G i) t * deriv (G j) t = 0)
    (ht : TensorData (T.pairTests n k G r s) ρ) (hs : ∑ i, ρ i < 1) :
    Tendsto (fun X => (∑ v ∈ Fintype.piFinset (B X ∘ Sum.elim (colors n k color) (fun _ : Bool => a))
        with Fresh (Setoid.ker v) ∧ separate (base (Setoid.ker v)),
        tensorAverage X (T.pairTests n k G r s) (v ∘ source n k id) none) /
        ((∏ j, ((n j).factorial : ℝ)) * ∏ j, ((k j).factorial : ℝ)))
      atTop (𝓝 (if n = k then boxMass (fun i => ξ (color i) * energy (G i)) n *
        T.pairMass ξ a r s else 0)) := by
  have hc : ∀ x, (∃ i, source n k (id : Bool → Bool) i = x) ∨ x ∈ (none : Option _) := by
    rintro ((i|j)|b)
    · exact .inl ⟨.inl (.inl i),rfl⟩
    · exact .inl ⟨.inr (.inl j),rfl⟩
    · exact .inl ⟨.inl (.inr b),rfl⟩
  obtain ⟨Φ,hΦ,hlim⟩ := tendsto_tensor_patterns hB (Sum.elim (colors n k color) (fun _ => a))
    (source n k id) none hc ht hs (by simp)
    (fun p => Fresh p ∧ separate (base p)) (by simp)
  have hd := hlim.div_const ((∏ j, ((n j).factorial : ℝ)) * ∏ j, ((k j).factorial : ℝ))
  convert hd using 2
  · apply congrArg (fun v : ℝ => v / ((∏ j, ((n j).factorial : ℝ)) *
      ∏ j, ((k j).factorial : ℝ)))
    apply sum_congr _ (fun _ _ => rfl)
    ext v
    simp only [mem_filter, Fintype.mem_piFinset]
  have heq := T.rectangle_sum ξ a horth ht hΦ
  refine Eq.trans ?_ (congrArg (fun v : ℝ => v / ((∏ j, ((n j).factorial : ℝ)) *
    ∏ j, ((k j).factorial : ℝ))) (heq.symm.trans ?_))
  swap
  · apply sum_congr _ (fun _ _ => rfl)
    ext q
    simp only [mem_filter]
  by_cases hnk : n = k
  · subst k
    rw [ite_eq_left rfl, ← baseMoment_div]
    have hn : (∏ j, ((n j).factorial : ℝ)) ≠ 0 := by positivity
    field_simp
    simp
  · simp [hnk]

end PrimeGapChains.TripleSieve
