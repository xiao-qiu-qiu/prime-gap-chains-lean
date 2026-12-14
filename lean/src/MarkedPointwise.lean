import MarkedSquare

open Finset Function
open scoped Classical
noncomputable section
namespace PrimeGapChains

variable {J κ : Type*} [Fintype J] [DecidableEq J]

theorem markedSquare_empty (color : J → κ) (B : κ → Finset ℕ) (G : J → ℝ → ℝ)
    (d : J → ℕ) (c : (J → ℕ) → ℝ) (F : ℝ → ℝ) (X : ℝ) (z : ℕ) :
    markedSquare color B G d c (Empty.elim : Empty → κ) (Empty.elim : Empty → Empty)
      none F X z = slotWeight color B G d c X z ^ 2 := by
  have hi (w : Empty → ℕ) : Injective w := fun {i} => isEmptyElim i
  simp [markedSquare, hi, primeMark]

variable [DecidableEq κ] {B : κ → Finset ℕ} {G : J → ℝ → ℝ}
  {d : J → ℕ} {c : (J → ℕ) → ℝ} {X : ℝ} {z : ℕ}

theorem markedSquare_single (color : J → κ) (k : κ) (F : ℝ → ℝ)
    (hB : Pairwise (fun j k => Disjoint (B j) (B k))) (hX : 1 < X) (hz : X < z)
    (h₀ : ∀ j, G j 0 = 1) (hG : ∀ j t, 1 ≤ t → G j t = 0)
    (hc : ∀ r ∉ degreeBox d, c r = 0) :
    markedSquare color B G d (deleteCoeff (univ.filter fun i => color i = k) c)
      (fun _ : Unit => k) (Empty.elim : Empty → Unit) (some ()) F X z =
        slotWeight color B G d c X z ^ 2 * (regionCount B k z : ℝ) := by
  let : DecidableEq Unit := fun _ _ => Classical.propDecidable _
  unfold markedSquare
  calc
    _ = ∑ a ∈ B k, if (z + a).Prime then slotWeight color B G d c X z ^ 2 else 0 := by
      refine sum_bij' (fun w _ => w ()) (fun a _ _ => a) ?_ ?_ ?_ ?_ ?_
      · exact fun w hw => Fintype.mem_piFinset.mp (mem_filter.mp hw).1 ()
      · exact fun a ha => mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => ha,
          fun {_ _} _ => Subsingleton.elim _ _⟩
      · intro w _
        funext i
        cases i
        rfl
      · intros
        rfl
      · intro w hw
        have ha : w () ∈ B k := Fintype.mem_piFinset.mp (mem_filter.mp hw).1 ()
        by_cases hp : (z + w ()).Prime
        · rw [slotWeight_erase color hB ha hX hz hp h₀ hG hc]
          simp [primeMark, hp, sdiff_singleton_eq_erase]
        · simp [primeMark, hp]
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, regionCount]

/-- Keep the ordered pairs of distinct prime shifts. The auxiliary channel is one
on these pairs, and every other summand in the marked square is nonnegative. -/
theorem le_markedSquare_double (color : J → κ) (k : κ) {F : ℝ → ℝ}
    (hB : Pairwise (fun j k => Disjoint (B j) (B k))) (hX : 1 < X) (hz : X < z)
    (h₀ : ∀ j, G j 0 = 1) (hG : ∀ j t, 1 ≤ t → G j t = 0)
    (hc : ∀ r ∉ degreeBox d, c r = 0) (hF₀ : F 0 = 1) (hF : ∀ t, 1 ≤ t → F t = 0) :
    slotWeight color B G d c X z ^ 2 * (regionCount B k z : ℝ) *
        ((regionCount B k z : ℝ) - 1) ≤
      markedSquare color B G d ((deleteCoeff (univ.filter fun i => color i = k))^[2] c)
        (fun _ : Bool => k) (fun _ : Unit => true) (some false) F X z := by
  let : DecidableEq Bool := fun _ _ => Classical.propDecidable _
  let U := (B k).filter (fun a => (z + a).Prime)
  let pair (p : ℕ × ℕ) (t : Bool) := cond t p.2 p.1
  have hinj : Injective pair := fun _ _ h =>
    Prod.ext (congrFun h false) (congrFun h true)
  calc
    _ = ∑ _ ∈ U.offDiag, slotWeight color B G d c X z ^ 2 := by
      have hle : U.card ≤ U.card * U.card := by
        by_cases h : U.card = 0
        · simp [h]
        exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
      rw [sum_const, nsmul_eq_mul, offDiag_card, Nat.cast_sub hle, Nat.cast_mul]
      change _ * (U.card : ℝ) * ((U.card : ℝ) - 1) = _
      ring
    _ ≤ _ := by
      unfold markedSquare
      refine sum_le_sum_of_injOn pair hinj.injOn ?_ ?_ ?_
      · rintro w hw
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
        obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hp
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
        · rintro (_ | _)
          · exact (mem_filter.mp ha).1
          · exact (mem_filter.mp hb).1
        · intro i j
          cases i <;> cases j <;> simp [pair, hab, hab.symm]
      · rintro ⟨a, b⟩ hp
        obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hp
        obtain ⟨ha, hpa⟩ := mem_filter.mp ha
        obtain ⟨hb, hpb⟩ := mem_filter.mp hb
        have him (j : κ) : B j \ univ.image (pair (a,b)) = ((B j).erase a).erase b := by
          ext x
          simp [pair]
          grind
        have haux := channelSum_prime hX hz hpb le_rfl hF hF₀
        rw [slotWeight_erase_two color hB ha hb hab hX hz hpa hpb h₀ hG hc]
        simp only [him]
        simp [primeMark, pair, hpa, haux]
      · intro w _ _
        simp only [Option.map_some, primeMark]
        split <;> positivity

end PrimeGapChains
