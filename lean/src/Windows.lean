import Geometry

/-! Placement of disjoint half-open windows and recovery of global prime indices. -/

open Filter Real

noncomputable section

namespace PrimeGapChains

variable {r K k : ℕ} {β : Fin K → ℝ} {ε X : ℝ}

/-- All primes of an interval in increasing order. The endpoints are immaterial. -/
structure PrimeListing (p : Fin r → ℕ) : Prop where
  ordered : StrictMono p
  prime : ∀ i, Nat.Prime (p i)
  complete : ∀ i j q, p i < q → q < p j → Nat.Prime q → ∃ t, p t = q

/-- Any contiguous block of the listing has consecutive global indices. -/
theorem PrimeListing.block {p : Fin r → ℕ} (hp : PrimeListing p) {a : ℕ} (ha : a + k < r) :
    ∃ n, ∀ j : ℕ, ∀ hj : j ≤ k, Nat.nth Nat.Prime (n + j) = p ⟨a + j, by omega⟩ := by
  refine ⟨Nat.count Nat.Prime (p ⟨a, by omega⟩), ?_⟩
  intro j hj
  induction j with
  | zero => exact Nat.nth_count (hp.prime _)
  | succ j ih =>
    let i : Fin r := ⟨a + j, by omega⟩
    let l : Fin r := ⟨a + (j + 1), by omega⟩
    have hlt : i < l := Fin.mk_lt_mk.mpr (by omega)
    have hnext := (Nat.nth_add_one_le_iff (p := Nat.Prime) Nat.infinite_setOfPred_prime
      (hq := hp.prime l) (n := Nat.count Nat.Prime (p ⟨a, by omega⟩) + j)).mpr
      ((ih (by omega)).trans_lt (hp.ordered hlt))
    refine hnext.eq_or_lt.resolve_right ?_
    intro hskip
    have hprev := (ih (by omega)).symm.trans_lt
      (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime (Nat.lt_succ_self _))
    obtain ⟨t, ht⟩ := hp.complete i l _ hprev hskip
      (Nat.nth_mem_of_infinite (p := Nat.Prime) Nat.infinite_setOfPred_prime _)
    have hit := hp.ordered.lt_iff_lt.mp (hprev.trans_eq ht.symm)
    have htl := hp.ordered.lt_iff_lt.mp (ht.trans_lt hskip)
    change a + j < t.val at hit
    change t.val < a + (j + 1) at htl
    omega

/-- Coordinates are measured in units of `log X`. The same translation applies to every node. -/
structure WindowLayout (β : Fin K → ℝ) (ε : ℝ) where
  left : Fin K → ℝ
  width : ℝ
  H : ℝ
  base : ℝ
  width_pos : 0 < width
  H_pos : 0 < H
  left_nonneg : ∀ i, 0 ≤ left i
  bounded : ∀ i, left i + width ≤ H
  separated : ∀ i j, i < j → left i + width < left j
  lower : ∀ i, 0 ≤ β i - base ∧ β i - base ≤ left i
  upper : ∀ i, left i + width ≤ β i - base + ε / 2

namespace WindowLayout

/-- Perturbation works even when every node in the original list is equal. -/
theorem exists_layout (hβ : Monotone β) (hε : 0 < ε) : Nonempty (WindowLayout β ε) := by
  obtain ⟨b, hb⟩ := (Set.finite_range β).bddBelow
  let w := ε / (8 * ((K : ℝ) + 1))
  have hw : 0 < w := by unfold w; positivity
  let l (i : Fin K) := β i - b + (i.val : ℝ) * (2 * w)
  obtain ⟨M, hM⟩ := (Set.finite_range l).bddAbove
  have hb' (i : Fin K) : 0 ≤ β i - b := sub_nonneg.mpr (hb (Set.mem_range_self i))
  have hl (i : Fin K) : β i - b ≤ l i := le_add_of_nonneg_right (by positivity)
  refine ⟨⟨l, w, max M 0 + w, b, hw, add_pos_of_nonneg_of_pos (le_max_right _ _) hw,
    fun i => (hb' i).trans (hl i), ?_, ?_, fun i => ⟨hb' i, hl i⟩, ?_⟩⟩
  · intro i
    exact add_le_add_left ((hM (Set.mem_range_self i)).trans (le_max_left _ _)) _
  · intro i j hij
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    unfold l
    linarith [hβ hij.le, mul_le_mul_of_nonneg_right hij' hw.le]
  · intro i
    have he : w * (8 * ((K : ℝ) + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    have hi : (i.val : ℝ) ≤ K := by exact_mod_cast i.isLt.le
    unfold l
    linarith [mul_le_mul_of_nonneg_right hi hw.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hw.le]

variable (W : WindowLayout β ε)

def Mem (X m p : ℝ) (i : Fin K) : Prop :=
  W.left i * log X ≤ p - m ∧ p - m < (W.left i + W.width) * log X

theorem bounds {m p : ℝ} {i : Fin K} (hX : 1 < X) (hp : W.Mem X m p i) :
    m ≤ p ∧ p ≤ m + W.H * log X := by
  have hl := (log_pos hX).le
  exact ⟨sub_nonneg.mp ((mul_nonneg (W.left_nonneg i) hl).trans hp.1),
    by linarith [hp.2, mul_le_mul_of_nonneg_right (W.bounded i) hl]⟩

theorem label_mono {m p q : ℝ} {i j : Fin K} (hX : 1 < X)
    (hp : W.Mem X m p i) (hq : W.Mem X m q j) (hpq : p ≤ q) : i ≤ j := by
  by_contra! hji
  linarith [hp.1, hq.2, mul_lt_mul_of_pos_right (W.separated j i hji) (log_pos hX)]

/-- The complement of the windows inside their span, including the left endpoints of gaps. -/
def Bad (X m q : ℝ) : Prop :=
  (∃ i j, W.left i * log X ≤ q - m ∧ q - m < (W.left j + W.width) * log X) ∧
    ∀ i, ¬ W.Mem X m q i

theorem primeListing_of_no_bad {m : ℕ} {p : Fin r → ℕ} (hord : StrictMono p)
    (hmem : ∀ t, Nat.Prime (p t) ∧ ∃ i, W.Mem X m (p t) i)
    (hfull : ∀ q : ℕ, Nat.Prime q → ∀ i, W.Mem X m q i → ∃ t, p t = q)
    (hbad : ∀ q : ℕ, W.Bad X m q → ¬ Nat.Prime q) : PrimeListing p := by
  refine ⟨hord, fun t => (hmem t).1, ?_⟩
  intro s t q hs ht hq
  obtain ⟨i, hi⟩ := (hmem s).2
  obtain ⟨j, hj⟩ := (hmem t).2
  by_contra hmiss
  apply hbad q _ hq
  refine ⟨⟨i, j, hi.1.trans ?_, lt_trans ?_ hj.2⟩, fun l hl => hmiss (hfull q hq l hl)⟩
  · exact sub_le_sub_right (Nat.cast_le.mpr hs.le) _
  · exact sub_lt_sub_right (Nat.cast_lt.mpr ht) _

private theorem approx {m p : ℝ} {i : Fin K} (hX : 1 < X) (hp : W.Mem X m p i) :
    (β i - W.base) * log X ≤ p - m ∧ p - m < (β i - W.base + ε / 2) * log X := by
  have hL := (log_pos hX).le
  exact ⟨(mul_le_mul_of_nonneg_right (W.lower i).2 hL).trans hp.1,
    hp.2.trans_le (mul_le_mul_of_nonneg_right (W.upper i) hL)⟩

/-- The denominator correction costs at most `H log 2 / log X` throughout the interval. -/
theorem gap_error {m p q : ℝ} {i j : Fin K} (hε : 0 < ε) (hX : 1 < X)
    (hscale : W.H * log 2 ≤ ε / 2 * log X) (hpX : X < p) (hp2 : p ≤ 2 * X)
    (hp : W.Mem X m p i) (hq : W.Mem X m q j) :
    |(q - p) / log p - (β j - β i)| < ε := by
  have hL := log_pos hX
  have hl := log_pos (hX.trans hpX)
  have hlog := log_le_log (by linarith : 0 < X) hpX.le
  have hlog' := log_le_log (by linarith : 0 < p) hp2
  rw [log_mul (by norm_num) (by linarith : X ≠ 0)] at hlog'
  have hδ (u v : Fin K) : β u - β v ≤ W.H := by
    linarith [(W.lower u).2, (W.lower v).1, W.bounded u, W.width_pos]
  have hcost (u v : Fin K) : (β u - β v) * (log p - log X) ≤ ε / 2 * log X := by
    calc
      _ ≤ W.H * (log p - log X) := mul_le_mul_of_nonneg_right (hδ u v) (sub_nonneg.mpr hlog)
      _ ≤ W.H * log 2 := mul_le_mul_of_nonneg_left (by linarith) W.H_pos.le
      _ ≤ _ := hscale
  obtain ⟨hpl, hpu⟩ := W.approx hX hp
  obtain ⟨hql, hqu⟩ := W.approx hX hq
  have he := mul_le_mul_of_nonneg_left hlog hε.le
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hl, div_lt_iff₀ hl]
  constructor
  · linarith [hcost j i]
  · linarith [hcost i j]

/-- A consecutive block in a complete local listing with strictly increasing labels. -/
def Detected (k : ℕ) (X : ℝ) (m : ℕ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℕ), PrimeListing p ∧
    ∃ (a : ℕ) (_ha : a + k < r) (f : Fin (k + 1) → Fin K), StrictMono f ∧
      ∀ j : Fin (k + 1), W.Mem X m (p ⟨a + j.val, by omega⟩) (f j)

/-- Distinct labels on a contiguous block are automatically strictly increasing. -/
theorem detected_of_injective {m a : ℕ} {p : Fin r → ℕ} (hX : 1 < X) (hp : PrimeListing p)
    (ha : a + k < r) (f : Fin (k + 1) → Fin K) (hf : Function.Injective f)
    (hmem : ∀ j : Fin (k + 1), W.Mem X m (p ⟨a + j.val, by omega⟩) (f j)) :
    W.Detected k X m := by
  refine ⟨r, p, hp, a, ha, f, ?_, hmem⟩
  intro i j hij
  apply lt_of_le_of_ne _ (hf.ne hij.ne)
  apply W.label_mono hX (hmem i) (hmem j)
  exact Nat.cast_le.mpr (hp.ordered.monotone (Fin.mk_le_mk.mpr (Nat.add_le_add_left hij.le a)))

/-- Uniform over starts and locally selected chains, with the first-prime bound retained
for the multiplicity estimate. -/
theorem eventually_box (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ m : ℕ, X < (m : ℝ) → (m : ℝ) + W.H * log X ≤ 2 * X →
      W.Detected k X m → ∃ n, InDyadic k X n ∧ InDifferenceBox k β ε n ∧
        (m : ℝ) ≤ primeAt n ∧ primeAt n ≤ (m : ℝ) + W.H * log X := by
  have hlarge := tendsto_log_atTop.eventually (eventually_ge_atTop (W.H * log 2 / (ε / 2)))
  filter_upwards [eventually_gt_atTop 1, hlarge] with X hX hL
  have hscale : W.H * log 2 ≤ ε / 2 * log X := by
    rw [mul_comm (ε / 2)]
    exact (div_le_iff₀ (by positivity : 0 < ε / 2)).mp hL
  rintro m hm hm' ⟨r, p, hp, a, ha, f, hf, hmem⟩
  obtain ⟨n, hn⟩ := hp.block ha
  have hwindow (j : ℕ) (hj : j ≤ k) : W.Mem X m (primeAt (n + j)) (f ⟨j, by omega⟩) := by
    rw [primeAt, hn j hj]
    exact hmem ⟨j, by omega⟩
  have hfirst := W.bounds hX (hwindow 0 (Nat.zero_le _))
  have hd : InDyadic k X n :=
    ⟨hm.trans_le hfirst.1, (W.bounds hX (hwindow k le_rfl)).2.trans hm'⟩
  refine ⟨n, hd, ⟨f, hf, ?_⟩, hfirst⟩
  intro j hj
  obtain ⟨hlo, hhi⟩ := hd.bounds hj.le
  exact W.gap_error hε hX hscale hlo hhi (hwindow j hj.le) (hwindow (j + 1) hj)

end WindowLayout

end PrimeGapChains

end
