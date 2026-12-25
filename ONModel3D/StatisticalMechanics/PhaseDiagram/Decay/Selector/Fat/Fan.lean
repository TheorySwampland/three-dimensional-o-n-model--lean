module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Meet

/-! The mean of a fat mark with a mirrored magnetic square is the sum of the paths through all
its marks, up to a small error, the second formula of lemma four of decay-vanish.md, section
five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory
open Mass (Space tours)
open Tube (gap dist)
open scoped Classical ENNReal

variable {α : ℝ} {H : ℕ → ℝ} {D b : ℕ} {V ι : Type} [Fintype V] {g : ℕ} {q : ι → ℕ} {s : V → ι} {r : V}

/-- The mean of the fat mark at a cell with a mirrored magnetic square. -/
def fan (T : Soup α H D b) (g : ℕ) (q : ι → ℕ) (s : V → ι) (r : V) (x₀ : Cell) (Q : Square) : ℝ :=
  ∑ z ∈ spots g (fun v => q (s v)) r x₀, if Apart z then
    (∏ v ∈ univ.erase r, pace α q s v) * meet α T.mass g Q (word g z) else 0

/-- The constant of the error. -/
def misses (α : ℝ) (H : ℕ → ℝ) (Q : Square) (M : ℝ) (V : Type) [Fintype V] : ℝ :=
  ∑ S : Finset V, ∑ l ∈ tours S.card S, 3 * α ^ S.card * miss α H Q M l

/-- All paths of a magnetic square through the marks. -/
def bundle (g : ℕ) (q : ι → ℕ) (s : V → ι) (r : V) (x₀ : Cell) (Q : Square) : ℝ≥0∞ :=
  ∑ k, crossings g q s r x₀ (fun u => ENNReal.ofReal (Q.first k u))
    fun u => ENNReal.ofReal (Q.second k u)

theorem sum_colour [Nonempty V] (z : V → Cell) : ∑ v, colour g z v = 1 :=
  Tube.sum_charge le_rfl one_ne_zero _

theorem mean_empty (T : Soup α H D b) (E : Type) [Fintype E] [IsEmpty E] (z : E → Cell)
    (c : E → ZMod 3) : mean (T.mass g E) z c = 1 := by
  have h1 : neutral c = {1} := by
    ext σ
    rw [neutral, mem_filter, mem_singleton]
    refine ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨mem_univ _, fun v => isEmptyElim v, fun A _ => ?_⟩⟩
    rw [A.eq_empty_of_isEmpty, sum_empty]
  rw [mean, h1, sum_singleton, T.empty, mul_one, turns, Equiv.Perm.cycleFactorsFinset_one, card_empty, pow_zero]

/-- The means of the paths and the other marks. -/
def strand (T : Soup α H D b) (g : ℕ) (Q : Square) (z : V → Cell) (l : List V) : ℝ :=
  (across g Q (l.map z)).toReal * mean (T.mass g {v // v ∉ l}) (fun v => z v) fun v => colour g z v

theorem strand_nonneg (T : Soup α H D b) (Q : Square) (z : V → Cell) (l : List V) :
    0 ≤ strand T g Q z l := mul_nonneg ENNReal.toReal_nonneg (mean_nonneg T _ _)

theorem meet_word (T : Soup α H D b) (Q : Square) (z : V → Cell) : meet α T.mass g Q (word g z) =
    ∑ S : Finset V, ∑ l ∈ tours S.card S, if ∑ v ∈ S, colour g z v = 1 then
      3 * α ^ S.card * strand T g Q z l else 0 := by
  rw [meet]
  refine sum_congr rfl fun S _ => sum_congr rfl fun l _ =>
    if_congr Iff.rfl (mul_assoc _ _ _) rfl

/-- The paths through all marks and the others. -/
theorem meet_split (T : Soup α H D b) (Q : Square) (r : V) (z : V → Cell) :
    |meet α T.mass g Q (word g z) - 3 * α ^ Fintype.card V *
      ∑ l ∈ tours (Fintype.card V) univ, (across g Q (l.map z)).toReal| ≤
    ∑ S ∈ (univ : Finset (Finset V)).filter (fun S => S ≠ univ ∧ S.Nonempty),
      ∑ l ∈ tours S.card S, 3 * α ^ S.card * strand T g Q z l := by
  have : Nonempty V := ⟨r⟩
  have hα := T.pos
  rw [meet_word, ← add_sum_erase _ _ (mem_univ (univ : Finset V))]
  have h1 : ∑ l ∈ tours (univ : Finset V).card univ, (if ∑ v ∈ univ, colour g z v = 1 then
      3 * α ^ (univ : Finset V).card * strand T g Q z l else 0) = 3 * α ^ Fintype.card V *
        ∑ l ∈ tours (Fintype.card V) univ, (across g Q (l.map z)).toReal := by
    rw [mul_sum, card_univ]
    refine sum_congr rfl fun l hl => ?_
    have h2 : IsEmpty {v // v ∉ l} := ⟨fun v => v.2 (((mem_tours_iff rfl).mp hl).2 v |>.mpr (mem_univ _))⟩
    rw [ite_eq_left (sum_colour z), strand, mean_empty T, mul_one]
  rw [h1, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h3 (S : Finset V) : |∑ l ∈ tours S.card S, (if ∑ v ∈ S, colour g z v = 1 then
      3 * α ^ S.card * strand T g Q z l else 0)| ≤ if S.Nonempty then
        ∑ l ∈ tours S.card S, 3 * α ^ S.card * strand T g Q z l else 0 := by
    have h4 (l : List V) : 0 ≤ 3 * α ^ S.card * strand T g Q z l :=
      mul_nonneg (by positivity) (strand_nonneg T Q z l)
    by_cases hS : S.Nonempty
    · rw [ite_eq_left hS]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
      split_ifs
      · rw [abs_of_nonneg (h4 l)]
      · rw [abs_zero]; exact h4 l
    · rw [ite_eq_right hS, not_nonempty_iff_eq_empty.mp hS]
      simp
  refine (sum_le_sum fun S _ => h3 S).trans (le_of_eq ?_)
  rw [← sum_filter]
  exact sum_congr (by ext S; simp) fun _ _ => rfl

theorem rate_pace (T : Soup α H D b) : ∏ v ∈ univ.erase r, rate q s v =
    ENNReal.ofReal (α ^ (Fintype.card V - 1) * ∏ v ∈ univ.erase r, pace α q s v) := by
  have h1 : (univ.erase r : Finset V).card = Fintype.card V - 1 := by
    rw [card_erase_of_mem (mem_univ r), card_univ]
  rw [← h1, ← prod_const, ← prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun v _ =>
    mul_nonneg T.pos.le (pace_nonneg T.pos q s v)]
  refine prod_congr rfl fun v _ => ?_
  rw [rate, pace, mul_div_cancel₀ _ T.pos.ne']

theorem across_ne_top {Q : Square} {M : ℝ} (hM : 0 ≤ M)
    (hQ : ∀ k y, Q.first k y ≤ M ∧ Q.second k y ≤ M) {l : List V}
    (hl : l ∈ tours (Fintype.card V) univ) (r : V) {z : V → Cell} (hz : Apart z) :
    across g Q (l.map z) ≠ ∞ := by
  obtain ⟨h1, h2⟩ := (mem_tours_iff rfl).mp hl
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (across_le hM hQ h1 (fun h => ?_) hz)
  have := (h2 r).mpr (mem_univ r)
  rw [h] at this
  exact absurd this (by simp)

theorem bundle_eq (T : Soup α H D b) {Q : Square} {M : ℝ} (hM : 0 ≤ M)
    (hQ : ∀ k y, Q.first k y ≤ M ∧ Q.second k y ≤ M) (x₀ : Cell) :
    3 * α * (bundle g q s r x₀ Q).toReal = ∑ z ∈ spots g (fun v => q (s v)) r x₀, if Apart z then
      (∏ v ∈ univ.erase r, pace α q s v) * (3 * α ^ Fintype.card V *
        ∑ l ∈ tours (Fintype.card V) univ, (across g Q (l.map z)).toReal) else 0 := by
  have h1 : bundle g q s r x₀ Q = ∑ z ∈ spots g (fun v => q (s v)) r x₀, if Apart z then
      (∏ v ∈ univ.erase r, rate q s v) * ∑ l ∈ tours (Fintype.card V) univ,
        across g Q (l.map z) else 0 := by
    simp only [bundle, crossings]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    split_ifs
    · rw [← mul_sum, sum_comm]; rfl
    · simp
  have hP : 0 ≤ ∏ v ∈ univ.erase r, pace α q s v := prod_nonneg fun v _ => pace_nonneg T.pos q s v
  have hα := T.pos
  have hfin (z : V → Cell) : (if Apart z then (∏ v ∈ univ.erase r, rate q s v) *
      ∑ l ∈ tours (Fintype.card V) univ, across g Q (l.map z) else 0) ≠ ∞ := by
    split_ifs with hz
    · exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun v _ => ENNReal.ofReal_ne_top)
        (ENNReal.sum_ne_top.mpr fun l hl => across_ne_top hM hQ hl r hz)
    · exact ENNReal.zero_ne_top
  rw [h1, ENNReal.toReal_sum fun z _ => hfin z, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  split_ifs with hz
  · rw [ENNReal.toReal_mul, rate_pace T, ENNReal.toReal_ofReal (mul_nonneg (by positivity) hP),
      ENNReal.toReal_sum fun l hl => across_ne_top hM hQ hl r hz]
    have h2 : α ^ Fintype.card V = α * α ^ (Fintype.card V - 1) := by
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
      rw [← pow_succ']; congr 1; omega
    rw [h2]
    ring
  · simp

/-- Only the paths through all marks count. -/
theorem fan_near (T : Soup α H D b) {Q : Square} {M : ℝ} (hM : 0 ≤ M)
    (hQ : ∀ k y, Q.first k y ≤ M ∧ Q.second k y ≤ M) {a a' : ℕ} (ha : 1 ≤ a)
    (hq : ∀ v, a ≤ q (s v) ∧ q (s v) ≤ a') (haa : a ≤ a') (hg : 2 * a' ≤ g) {x₀ : Cell}
    (hD : ∀ z ∈ spots g (fun v => q (s v)) r x₀, ∀ v, z v ∈ cube D g) :
    |fan T g q s r x₀ Q - 3 * α * (bundle g q s r x₀ Q).toReal| ≤
      side g ^ 3 * (misses α H Q M V * loss a a') := by
  have hα := T.pos
  have hP : 0 ≤ ∏ v ∈ univ.erase r, pace α q s v := prod_nonneg fun v _ => pace_nonneg T.pos q s v
  rw [bundle_eq T hM hQ, fan, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let F := (univ : Finset (Finset V)).filter fun S => S ≠ univ ∧ S.Nonempty
  have h1 (z : V → Cell) : |(if Apart z then (∏ v ∈ univ.erase r, pace α q s v) *
      meet α T.mass g Q (word g z) else 0) - (if Apart z then (∏ v ∈ univ.erase r, pace α q s v) *
        (3 * α ^ Fintype.card V * ∑ l ∈ tours (Fintype.card V) univ,
          (across g Q (l.map z)).toReal) else 0)| ≤ ∑ S ∈ F, ∑ l ∈ tours S.card S, 3 * α ^ S.card *
        if Apart z then (∏ v ∈ univ.erase r, pace α q s v) * strand T g Q z l else 0 := by
    split_ifs with hz
    · rw [← mul_sub, abs_mul, abs_of_nonneg hP]
      refine (mul_le_mul_of_nonneg_left (meet_split T Q r z) hP).trans_eq ?_
      rw [mul_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by ring
    · simp
  refine (sum_le_sum fun z _ => h1 z).trans ?_
  rw [sum_comm, misses, sum_mul, mul_sum]
  have hs := side_pos g
  have hmiss (l : List V) : 0 ≤ miss α H Q M l := by
    have := Real.log_pos one_lt_two
    rw [miss]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hM hM)) (by positivity)) (mul_nonneg weights_nonneg (abs_nonneg _))) (by positivity))
        (mul_nonneg (Nat.cast_nonneg _) trees_nonneg)
  refine (sum_le_sum fun S hS => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun S _ _ => mul_nonneg (by positivity) (mul_nonneg (sum_nonneg fun l _ =>
      mul_nonneg (by positivity) (hmiss l)) (loss_nonneg haa)))
  obtain ⟨hS1, hS2⟩ := (mem_filter.mp hS).2
  rw [sum_comm, sum_mul, mul_sum]
  refine sum_le_sum fun l hl => ?_
  obtain ⟨h2, h3⟩ := (mem_tours_iff rfl).mp hl
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ ∉ S := by
    by_contra hn
    push Not at hn
    exact hS1 (eq_univ_iff_forall.mpr hn)
  have h4 := miss_le (r := r) (x₀ := x₀) T hM hQ h2 (fun h => by
    obtain ⟨u, hu⟩ := hS2
    have := (h3 u).mpr hu
    rw [h] at this
    exact absurd this (by simp)) (fun h => hv₀ ((h3 v₀).mp h)) ha hq haa hg hD
  rw [← mul_sum]
  calc _ ≤ 3 * α ^ S.card * (side g ^ 3 * (miss α H Q M l * loss a a')) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
