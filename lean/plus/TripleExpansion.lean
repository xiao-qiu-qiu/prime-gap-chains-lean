import TriplePattern

open Finset Function
open scoped Classical
noncomputable section
namespace PrimeGapChains.TripleSieve
open PatternSplit SlotPattern

variable {J κ : Type*} [Fintype J] [DecidableEq J]

def piece (T : TripleSieve) (r : TripleIndex) (X : ℝ) (z : ℕ) (w : Bool → ℕ) :=
  channelSum X (T.G r) z (w false) * channelSum X (T.F r) z (w true)

def rectCross (T : TripleSieve) (X : ℝ) (B : κ → Finset ℕ) (color : J → κ)
    (a : κ) (G : J → ℝ → ℝ) (r s : TripleIndex) (n k : J → ℕ) :=
  (1 / X) * ∑ z ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
    ∑ w ∈ Fintype.piFinset (fun _ : Bool => B a) with Injective w,
      T.piece r X z w * T.piece s X z w *
        slotSum color (fun c => B c \ univ.image w) (fun j t => channelSum X (G j) z t) n *
        slotSum color (fun c => B c \ univ.image w) (fun j t => channelSum X (G j) z t) k

private def choices (B : κ → Finset ℕ) (color : J → κ) (w : Bool → ℕ) (n : J → ℕ) :=
  (Fintype.piFinset (fun i : Slot n => B (color i.1) \ univ.image w)).filter Injective

private def combined (B : κ → Finset ℕ) (color : J → κ) (a : κ) (n k : J → ℕ) :=
  (Fintype.piFinset (B ∘ Sum.elim (colors n k color) (fun _ : Bool => a))).filter
    fun v => Fresh (Setoid.ker v) ∧ separate (base (Setoid.ker v))

private def assemble {n k : J → ℕ} (w : Bool → ℕ) (l : Slot n → ℕ) (r : Slot k → ℕ) :
    Indices n k Bool → ℕ := Sum.elim (Sum.elim l r) w

private theorem assemble_mem (B : κ → Finset ℕ) (color : J → κ) (a : κ) (n k : J → ℕ)
    (w : Bool → ℕ) (l : Slot n → ℕ) (r : Slot k → ℕ) :
    assemble w l r ∈ combined B color a n k ↔
      w ∈ (Fintype.piFinset (fun _ : Bool => B a)).filter Injective ∧
      (l, r) ∈ choices B color w n ×ˢ choices B color w k := by
  simp only [combined, choices, mem_product, mem_filter, Fintype.mem_piFinset, mem_sdiff]
  constructor
  · rintro ⟨h, ⟨hn, hw⟩, hl, hr⟩
    refine ⟨⟨fun i => h (.inr i), fun i j he => hw i j he⟩,
      ⟨fun i => ⟨h (.inl (.inl i)), ?_⟩, fun i j he => hl i j he⟩,
      ⟨fun i => ⟨h (.inl (.inr i)), ?_⟩, fun i j he => hr i j he⟩⟩
    · intro hi
      obtain ⟨j, _, hj⟩ := mem_image.mp hi
      exact hn (.inl i) j hj.symm
    · intro hi
      obtain ⟨j, _, hj⟩ := mem_image.mp hi
      exact hn (.inr i) j hj.symm
  · rintro ⟨⟨hw, hi⟩, ⟨hl, hli⟩, hr, hri⟩
    refine ⟨?_, ⟨?_, fun _ _ h => hi h⟩, fun _ _ h => hli h, fun _ _ h => hri h⟩
    · rintro ((i|j)|v)
      · exact (hl i).1
      · exact (hr j).1
      · exact hw v
    · rintro (i|j) v h
      · exact (hl i).2 (mem_image.mpr ⟨v, mem_univ _, Eq.symm h⟩)
      · exact (hr j).2 (mem_image.mpr ⟨v, mem_univ _, Eq.symm h⟩)

private theorem split_combined (B : κ → Finset ℕ) (color : J → κ) (a : κ) (n k : J → ℕ)
    (f : (Indices n k Bool → ℕ) → ℝ) :
    (∑ v ∈ combined B color a n k, f v) =
      ∑ w ∈ Fintype.piFinset (fun _ : Bool => B a) with Injective w,
        ∑ l ∈ choices B color w n, ∑ r ∈ choices B color w k, f (assemble w l r) := by
  let W := (Fintype.piFinset (fun _ : Bool => B a)).filter Injective
  let C := fun w : Bool → ℕ => choices B color w n ×ˢ choices B color w k
  let join := fun v : Σ _w : Bool → ℕ, (Slot n → ℕ) × (Slot k → ℕ) =>
    assemble v.1 v.2.1 v.2.2
  let split := fun v : Indices n k Bool → ℕ =>
    (⟨fun i => v (.inr i), fun i => v (.inl (.inl i)), fun i => v (.inl (.inr i))⟩ :
      Σ _w : Bool → ℕ, (Slot n → ℕ) × (Slot k → ℕ))
  have hs (v) : join (split v) = v := by funext i; rcases i with (i|j)|x <;> rfl
  have hmem (v) : join v ∈ combined B color a n k ↔ v ∈ W.sigma C := by
    rw [mem_sigma]
    exact assemble_mem B color a n k _ _ _
  refine Eq.trans (b := ∑ v ∈ W.sigma C, f (join v)) ?_ ?_
  · refine sum_bij' (fun v _ => split v) (fun v _ => join v) ?_ ?_ ?_ ?_ ?_
    · exact fun v hv => (hmem _).mp ((hs v).symm ▸ hv)
    · exact fun v hv => (hmem _).mpr hv
    · exact fun v _ => hs v
    · exact fun _ _ => rfl
    · exact fun v _ => congrArg f (hs v).symm
  · rw [sum_sigma]
    refine sum_congr rfl fun w _ => ?_
    rw [show C w = choices B color w n ×ˢ choices B color w k from rfl, sum_product]

def rectCrossWith (T : TripleSieve) (X : ℝ) (B : κ → Finset ℕ) (color : J → κ)
    (a : κ) (G : J → ℝ → ℝ) (r s : TripleIndex) (n k : J → ℕ) (W : ℕ → ℕ → ℝ) :=
  (1 / X) * ∑ z ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
    ∑ w ∈ Fintype.piFinset (fun _ : Bool => B a) with Injective w,
      T.piece r X z w * T.piece s X z w * W z (w true) *
        slotSum color (fun c => B c \ univ.image w) (fun j t => channelSum X (G j) z t) n *
        slotSum color (fun c => B c \ univ.image w) (fun j t => channelSum X (G j) z t) k

theorem rect_expansion_with (T : TripleSieve) (X : ℝ) (B : κ → Finset ℕ) (color : J → κ)
    (a : κ) (G : J → ℝ → ℝ) (r s : TripleIndex) (n k : J → ℕ) (W : ℕ → ℕ → ℝ) :
    (∑ v ∈ Fintype.piFinset (B ∘ Sum.elim (colors n k color) (fun _ : Bool => a))
      with Fresh (Setoid.ker v) ∧ separate (base (Setoid.ker v)),
        1 / X * ∑ z ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          (∏ i, channelSum X (T.pairTests n k G r s i) z ((v ∘ source n k id) i)) *
            W z (v (.inr true))) /
        ((∏ j, ((n j).factorial : ℝ)) * ∏ j, ((k j).factorial : ℝ)) =
    T.rectCrossWith X B color a G r s n k W := by
  unfold rectCrossWith
  rw [← mul_sum, sum_comm, mul_div_assoc, sum_div]
  apply congrArg (fun t : ℝ => 1 / X * t)
  refine sum_congr rfl fun z _ => ?_
  let f := fun v : Indices n k Bool → ℕ =>
    (∏ i, channelSum X (T.pairTests n k G r s i) z ((v ∘ source n k id) i)) *
      W z (v (.inr true))
  change (∑ v ∈ combined B color a n k, f v) / _ = _
  rw [split_combined B color a n k, sum_div]
  refine sum_congr rfl fun w _ => ?_
  let g := fun (d : J → ℕ) (v : Slot d → ℕ) => ∏ i, channelSum X (G i.1) z (v i)
  let H := T.piece r X z w * T.piece s X z w * W z (w true)
  have he (l : Slot n → ℕ) (q : Slot k → ℕ) :
      f (assemble w l q) = H * g n l * g k q := by
    unfold f H piece g
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type,
      Fintype.prod_bool, Fintype.prod_bool]
    simp only [pairTests, rectangle, comp_apply, source, assemble, Sum.elim_inl, Sum.elim_inr,
      id_eq, Bool.false_eq_true, ↓reduceIte]
    ring
  simp_rw [he]
  rw [show (∑ l ∈ choices B color w n, ∑ q ∈ choices B color w k, H * g n l * g k q) =
      H * (∑ l ∈ choices B color w n, g n l) * ∑ q ∈ choices B color w k, g k q by
    simp_rw [← mul_sum]; rw [← sum_mul, ← mul_sum]]
  unfold slotSum
  rw [← div_mul_div_comm, mul_div_assoc]
  rfl

theorem rect_expansion (T : TripleSieve) (X : ℝ) (B : κ → Finset ℕ) (color : J → κ)
    (a : κ) (G : J → ℝ → ℝ) (r s : TripleIndex) (n k : J → ℕ) :
    (∑ v ∈ Fintype.piFinset (B ∘ Sum.elim (colors n k color) (fun _ : Bool => a))
      with Fresh (Setoid.ker v) ∧ separate (base (Setoid.ker v)),
        tensorAverage X (T.pairTests n k G r s) (v ∘ source n k id) none) /
        ((∏ j, ((n j).factorial : ℝ)) * ∏ j, ((k j).factorial : ℝ)) =
    T.rectCross X B color a G r s n k := by
  simpa only [tensorAverage,primeMark,one_mul,mul_one,rectCross,rectCrossWith] using
    T.rect_expansion_with X B color a G r s n k (fun _ _ => 1)

end PrimeGapChains.TripleSieve
