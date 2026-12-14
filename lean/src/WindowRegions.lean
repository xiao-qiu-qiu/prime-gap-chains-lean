import PatternMoment
import WindowIntervals
import Listing
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn

/-! The regions for the moment computation and the label word enumerate the same primes. -/

open Finset Filter Real
namespace PrimeGapChains.WindowLayout

variable {K : ℕ} {β : Fin K → ℝ} {ε X : ℝ} (V : WindowLayout β ε)

theorem regions : Regions V.block V.lengths := by
  refine ⟨V.lengths_pos, V.block_size, ?_, ⟨V.H + 1, by linarith [V.H_pos], ?_⟩,
    ⟨K + 1, fun i => Eventually.of_forall fun X => V.block_intervals X i⟩⟩
  · filter_upwards [eventually_gt_atTop 1] with X hX
    have hnone (i : Fin K) : Disjoint (V.block X none) (V.shifts X i) := by
      exact disjoint_left.mpr fun x hx hi => (mem_sdiff.mp hx).2 (V.mem_covered.mpr ⟨i, hi⟩)
    rintro (_ | i) (_ | j) hij
    · exact (hij rfl).elim
    · exact hnone j
    · exact (hnone i).symm
    · exact V.shifts_disjoint hX (fun he => hij (congrArg some he))
  · intro c
    filter_upwards [eventually_gt_atTop 1] with X hX
    intro a ha
    cases c with
    | none => exact (Nat.lt_ceil.mp (mem_range.mp (mem_sdiff.mp ha).1)).le
    | some i =>
      exact (V.mem_shifts.mp ha).2.le.trans (mul_le_mul_of_nonneg_right
        ((V.bounded i).trans (le_add_of_nonneg_right zero_le_one)) (log_pos hX).le)

theorem mem_iff_shift (hX : 1 < X) {n q : ℕ} {i : Fin K} :
    V.Mem X n q i ↔ ∃ a ∈ V.shifts X i, n + a = q := by
  constructor
  · intro hm
    have hle := Nat.cast_le.mp (V.bounds hX hm).1
    refine ⟨q - n, V.mem_shifts.mpr ?_, Nat.add_sub_of_le hle⟩
    rw [Nat.cast_sub hle]
    exact hm
  · rintro ⟨a, ha, rfl⟩
    simpa only [Mem, Nat.cast_add, add_sub_cancel_left] using V.mem_shifts.mp ha

private theorem no_bad (hX : 1 < X) (n : ℕ)
    (h : #{a ∈ V.block X none | Nat.Prime (n + a)} = 0) :
    ∀ q : ℕ, V.Bad X n q → ¬Nat.Prime q := by
  rintro q ⟨⟨i, j, hlo, hhi⟩, hempty⟩ hq
  have hle : n ≤ q := Nat.cast_le.mp (sub_nonneg.mp
    ((mul_nonneg (V.left_nonneg i) (log_pos hX).le).trans hlo))
  have ha : q - n ∈ V.block X none := by
    refine mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr ?_), ?_⟩
    · rw [Nat.cast_sub hle]
      exact hhi.trans_le (mul_le_mul_of_nonneg_right
        ((V.bounded j).trans (le_add_of_nonneg_right zero_le_one)) (log_pos hX).le)
    · intro hc
      obtain ⟨k, hk⟩ := V.mem_covered.mp hc
      exact hempty k ((V.mem_iff_shift hX).mpr ⟨_, hk, Nat.add_sub_of_le hle⟩)
  exact (card_pos.mpr ⟨q - n, mem_filter.mpr ⟨ha, by rwa [Nat.add_sub_of_le hle]⟩⟩).ne' h

theorem listing_counts (hX : 1 < X) (n : ℕ) :
    ∃ w : List (Fin K), V.Listing X n w ∧
      ∀ i, w.count i = #{a ∈ V.shifts X i | Nat.Prime (n + a)} := by
  let T := (V.covered X).filter fun a => Nat.Prime (n + a)
  let e := T.orderEmbOfFin rfl
  have he (j) : e j ∈ T := T.orderEmbOfFin_mem rfl j
  have honto {a : ℕ} (ha : a ∈ T) : ∃ j, e j = a := by
    change a ∈ Set.range e
    rw [show Set.range e = _ from T.range_orderEmbOfFin rfl]
    exact ha
  choose f hf using fun j => V.mem_covered.mp (mem_filter.mp (he j)).1
  have hlabel (j) (i) : f j = i ↔ e j ∈ V.shifts X i := by
    constructor
    · rintro rfl
      exact hf j
    · exact fun hi => by_contra fun h => disjoint_left.mp (V.shifts_disjoint hX h) (hf j) hi
  refine ⟨List.ofFn f, ⟨?_⟩, ?_⟩
  · let cast := Fin.cast (List.length_ofFn (f := f))
    refine ⟨fun t => n + e (cast t), ?_, ?_, ?_⟩
    · intro i j hij
      exact Nat.add_lt_add_left (e.strictMono (show cast i < cast j from hij)) n
    · intro t
      rw [List.get_ofFn]
      exact ⟨(mem_filter.mp (he (cast t))).2,
        (V.mem_iff_shift hX).mpr ⟨e (cast t), hf (cast t), rfl⟩⟩
    · intro q hq i hmem
      obtain ⟨a, ha, rfl⟩ := (V.mem_iff_shift hX).mp hmem
      obtain ⟨j, hj⟩ := honto (a := a) (mem_filter.mpr ⟨V.mem_covered.mpr ⟨i, ha⟩, hq⟩)
      exact ⟨Fin.cast (List.length_ofFn (f := f)).symm j, congrArg (n + ·) hj⟩
  · intro i
    rw [List.count_ofFn, ← card_image_of_injective _ e.injective]
    congr 1
    ext a
    constructor
    · intro ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨(hlabel j i).mp (mem_filter.mp hj).2, (mem_filter.mp (he j)).2⟩
    · intro ha
      obtain ⟨ha, hp⟩ := mem_filter.mp ha
      obtain ⟨j, hj⟩ := honto (a := a) (mem_filter.mpr ⟨V.mem_covered.mpr ⟨i, ha⟩, hp⟩)
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (hlabel j i).mpr (hj ▸ ha)⟩, hj⟩

theorem exists_regions :
    ∃ (B : ℝ → Option (Fin K) → Finset ℕ) (ξ : Option (Fin K) → ℝ), Regions B ξ ∧
      ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, ∃ w : List (Fin K), V.Listing X n w ∧
        (∀ i, w.count i = #{a ∈ B X (some i) | Nat.Prime (n + a)}) ∧
        (#{a ∈ B X none | Nat.Prime (n + a)} = 0 → ∀ q : ℕ, V.Bad X n q → ¬Nat.Prime q) := by
  refine ⟨V.block, V.lengths, V.regions, ?_⟩
  filter_upwards [eventually_gt_atTop 1] with X hX
  intro n
  obtain ⟨w, hw, hc⟩ := V.listing_counts hX n
  exact ⟨w, hw, hc, V.no_bad hX n⟩

end PrimeGapChains.WindowLayout
