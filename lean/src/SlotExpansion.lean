import SlotPattern
import SlotWeight

/-! Exact expansion of two independent slot sums with shared fresh auxiliary shifts. -/

open Finset Function
open scoped Classical
noncomputable section
namespace PrimeGapChains.SlotPattern
open PatternSplit

variable {J κ A P : Type*} [Fintype J] [DecidableEq J] [Fintype A] [Fintype P]

def factorialProd (n : J → ℕ) : ℝ := ∏ j, ((n j).factorial : ℝ)

private def assignments (B : κ → Finset ℕ) (color : J → κ) (w : A → ℕ) (n : J → ℕ) :=
  (Fintype.piFinset (fun i : Slot n => B (color i.1) \ univ.image w)).filter Injective

private def whole (B : κ → Finset ℕ) (color : J → κ) (aux : A → κ) (n k : J → ℕ) :=
  (Fintype.piFinset (B ∘ Sum.elim (colors n k color) aux)).filter
    fun a => Fresh (Setoid.ker a) ∧ separate (base (Setoid.ker a))

private def joinSlots {n k : J → ℕ} (w : A → ℕ) (l : Slot n → ℕ) (r : Slot k → ℕ) :
    Indices n k A → ℕ := Sum.elim (Sum.elim l r) w

private theorem join_mem (B : κ → Finset ℕ) (color : J → κ) (aux : A → κ) (n k : J → ℕ)
    (w : A → ℕ) (l : Slot n → ℕ) (r : Slot k → ℕ) :
    joinSlots w l r ∈ whole B color aux n k ↔
      w ∈ (Fintype.piFinset (B ∘ aux)).filter Injective ∧
      (l, r) ∈ assignments B color w n ×ˢ assignments B color w k := by
  simp only [whole, assignments, mem_product, mem_filter, Fintype.mem_piFinset, mem_sdiff]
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
    · rintro ((i|j)|a)
      · exact (hl i).1
      · exact (hr j).1
      · exact hw a
    · rintro (i|j) a h
      · exact (hl i).2 (mem_image.mpr ⟨a, mem_univ _, Eq.symm h⟩)
      · exact (hr j).2 (mem_image.mpr ⟨a, mem_univ _, Eq.symm h⟩)

private theorem split_slots (B : κ → Finset ℕ) (color : J → κ) (aux : A → κ) (n k : J → ℕ)
    (f : (Indices n k A → ℕ) → ℝ) :
    (∑ a ∈ whole B color aux n k, f a) =
      ∑ w ∈ Fintype.piFinset (B ∘ aux) with Injective w,
        ∑ l ∈ assignments B color w n, ∑ r ∈ assignments B color w k, f (joinSlots w l r) := by
  let W := (Fintype.piFinset (B ∘ aux)).filter Injective
  let C := fun w : A → ℕ => assignments B color w n ×ˢ assignments B color w k
  let join := fun v : Σ _w : A → ℕ, (Slot n → ℕ) × (Slot k → ℕ) =>
    joinSlots v.1 v.2.1 v.2.2
  let split := fun a : Indices n k A → ℕ =>
    (⟨fun i => a (.inr i), fun i => a (.inl (.inl i)), fun i => a (.inl (.inr i))⟩ :
      Σ _w : A → ℕ, (Slot n → ℕ) × (Slot k → ℕ))
  have hs (a) : join (split a) = a := by funext i; rcases i with (i|j)|a <;> rfl
  have hmem (v) : join v ∈ whole B color aux n k ↔ v ∈ W.sigma C := by
    rw [mem_sigma]
    exact join_mem B color aux n k _ _ _
  refine Eq.trans (b := ∑ v ∈ W.sigma C, f (join v)) ?_ ?_
  · refine sum_bij' (fun a _ => split a) (fun v _ => join v) ?_ ?_ ?_ ?_ ?_
    · exact fun a ha => (hmem _).mp ((hs a).symm ▸ ha)
    · exact fun v hv => (hmem _).mpr hv
    · exact fun a _ => hs a
    · exact fun _ _ => rfl
    · exact fun a _ => congrArg f (hs a).symm
  · rw [sum_sigma]
    refine sum_congr rfl fun w _ => ?_
    rw [show C w = assignments B color w n ×ˢ assignments B color w k from rfl, sum_product]

private theorem slots_product (X : ℝ) (B : κ → Finset ℕ) (color : J → κ) (e : P → A)
    (m : Option A) (G : J → ℝ → ℝ) (F : ℝ → ℝ) (n k : J → ℕ) (w : A → ℕ) (z : ℕ) :
    (∑ l ∈ assignments B color w n, ∑ r ∈ assignments B color w k,
      primeMark ((m.map Sum.inr).map (joinSlots w l r)) z *
        ∏ i, channelSum X (tests n k P G F i) z ((joinSlots w l r ∘ source n k e) i)) /
        (factorialProd n * factorialProd k) =
    primeMark (m.map w) z * (∏ i : P, channelSum X F z (w (e i))) ^ 2 *
      slotSum color (fun c => B c \ univ.image w) (fun j t => channelSum X (G j) z t) n *
      slotSum color (fun c => B c \ univ.image w) (fun j t => channelSum X (G j) z t) k := by
  let f := fun (d : J → ℕ) (a : Slot d → ℕ) => ∏ i, channelSum X (G i.1) z (a i)
  let H := primeMark (m.map w) z * (∏ i : P, channelSum X F z (w (e i))) ^ 2
  have he (l : Slot n → ℕ) (r : Slot k → ℕ) :
      primeMark ((m.map Sum.inr).map (joinSlots w l r)) z *
        (∏ i, channelSum X (tests n k P G F i) z ((joinSlots w l r ∘ source n k e) i)) =
      H * f n l * f k r := by
    have hm : (m.map Sum.inr).map (joinSlots w l r) = m.map w := by cases m <;> rfl
    rw [hm, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
    change primeMark (m.map w) z * ((f n l * ∏ i : P, channelSum X F z (w (e i))) *
      (f k r * ∏ i : P, channelSum X F z (w (e i)))) = _
    unfold H
    ring
  simp_rw [he]
  rw [show (∑ l ∈ assignments B color w n, ∑ r ∈ assignments B color w k, H * f n l * f k r) =
      H * (∑ l ∈ assignments B color w n, f n l) * ∑ r ∈ assignments B color w k, f k r by
    simp_rw [← mul_sum]; rw [← sum_mul, ← mul_sum]]
  unfold slotSum
  rw [← div_mul_div_comm, mul_div_assoc]
  rfl

theorem slot_expansion (X : ℝ) (B : κ → Finset ℕ) (color : J → κ) (aux : A → κ)
    (e : P → A) (m : Option A) (G : J → ℝ → ℝ) (F : ℝ → ℝ) (n k : J → ℕ) :
    (∑ a ∈ Fintype.piFinset (B ∘ Sum.elim (colors n k color) aux)
      with Fresh (Setoid.ker a) ∧ separate (base (Setoid.ker a)),
        tensorAverage X (tests n k P G F) (a ∘ source n k e) ((m.map Sum.inr).map a)) /
        (factorialProd n * factorialProd k) =
    (1 / X) * ∑ z ∈ Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
      ∑ w ∈ Fintype.piFinset (B ∘ aux) with Injective w,
        primeMark (m.map w) z * (∏ i : P, channelSum X F z (w (e i))) ^ 2 *
          slotSum color (fun c => B c \ univ.image w) (fun j t => channelSum X (G j) z t) n *
          slotSum color (fun c => B c \ univ.image w) (fun j t => channelSum X (G j) z t) k := by
  unfold tensorAverage
  rw [← mul_sum, sum_comm, mul_div_assoc, sum_div]
  apply congrArg (fun t : ℝ => 1 / X * t)
  refine sum_congr rfl fun z _ => ?_
  let f := fun a : Indices n k A → ℕ => primeMark ((m.map Sum.inr).map a) z *
    ∏ i, channelSum X (tests n k P G F i) z ((a ∘ source n k e) i)
  change (∑ a ∈ whole B color aux n k, f a) / (factorialProd n * factorialProd k) = _
  rw [split_slots B color aux n k, sum_div]
  exact sum_congr rfl fun w _ => slots_product X B color e m G F n k w z

end PrimeGapChains.SlotPattern
