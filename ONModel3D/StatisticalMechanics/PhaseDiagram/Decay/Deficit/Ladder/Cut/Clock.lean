module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Cut
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Cut
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Adapted segments of the time for products of two matrices whose rows carry a time: the
clock is the product of the squares of the norms of the rows so far. On a segment without its last
step the product of the norms is small, and so is the square sum over the segments. See
positive/insert.md (9), the rough estimate, the first case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (within norm_within_le)

variable {O D O' D' : Type} [Fintype O] [Fintype D] [DecidableEq D] [Fintype O'] [Fintype D']
  [DecidableEq D'] {β : Type} {K : ℕ}

/-- The times of a segment without its last step. -/
def part (K : ℕ) (f : ℕ → β) (b : β) : Finset ℕ := by
  classical exact {j ∈ range K | f j = b ∧ ¬ Row.Stop f j}

theorem mem_part {f : ℕ → β} {b : β} {j : ℕ} : j ∈ part K f b ↔ j < K ∧ f j = b ∧ ¬ Row.Stop f j := by
  simp only [part, mem_filter, mem_range]

omit [Fintype D] [DecidableEq D] [Fintype O] in
theorem within_within (time : O → ℕ) {J J' : Finset ℕ} (h : J ⊆ J') (X : Matrix O D ℝ) :
    within time J (within time J' X) = within time J X := by
  refine Matrix.ext fun o x => ?_
  simp only [within, of_apply]
  by_cases h1 : time o ∈ J
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (h h1)]
  · rw [ite_eq_right h1, ite_eq_right h1]

theorem within_mono (time : O → ℕ) {J J' : Finset ℕ} (h : J ⊆ J') (X : Matrix O D ℝ) :
    norm 4 (within time J X) ≤ norm 4 (within time J' X) := by
  rw [← within_within time h X]; exact norm_within_le time J _

/-- A segment without its last step is empty or lies between two times with the same label. -/
theorem part_interval {f : ℕ → β} (b : β) :
    part K f b = ∅ ∨ ∃ i e, i ≤ e ∧ e ≤ K ∧ f i = f e ∧ part K f b ⊆ Ico i e := by
  rcases (part K f b).eq_empty_or_nonempty with h | h
  · exact .inl h
  · refine .inr ⟨(part K f b).min' h, (part K f b).max' h + 1, ?_, ?_, ?_, fun j hj => ?_⟩
    · exact ((part K f b).min'_le_max' h).trans (Nat.le_succ _)
    · exact (mem_part.mp ((part K f b).max'_mem h)).1
    · have h1 := mem_part.mp ((part K f b).min'_mem h)
      have h2 := mem_part.mp ((part K f b).max'_mem h)
      have h3 : f ((part K f b).max' h + 1) = f ((part K f b).max' h) := not_not.mp h2.2.2
      rw [h1.2.1, h3, h2.2.1]
    · exact mem_Ico.mpr ⟨(part K f b).min'_le j hj, Nat.lt_succ_of_le ((part K f b).le_max' j hj)⟩

/-- The product of the norms of the rows before a time. -/
def product (time : O → ℕ) (time' : O' → ℕ) (X : Matrix O D ℝ) (Y : Matrix O' D' ℝ) (j : ℕ) : ℝ :=
  (norm 2 (within time (range j) X) * norm 4 (within time' (range j) Y)) ^ 2

/-- The clock of a pair of matrices. -/
def clock (time : O → ℕ) (time' : O' → ℕ) (X : Matrix O D ℝ) (Y : Matrix O' D' ℝ) (j : ℕ) : ℝ :=
  product time time' X Y (j+1) - product time time' X Y j

theorem square_split (time : O → ℕ) (X : Matrix O D ℝ) {i j : ℕ} (h : i ≤ j) :
    norm 2 (within time (range j) X) ^ 2 = norm 2 (within time (range i) X) ^ 2 +
      norm 2 (within time (Ico i j) X) ^ 2 := by
  simp only [norm_two_sq, ← sum_add_distrib]
  refine sum_congr rfl fun o _ => sum_congr rfl fun x _ => ?_
  simp only [within, of_apply, mem_range, mem_Ico]
  by_cases h1 : time o < i
  · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right (by omega)]; ring
  · by_cases h2 : time o < j
    · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left ⟨by omega,h2⟩]; ring
    · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (by omega)]; ring

/-- The rows between two times against the clock. -/
theorem segment_le (time : O → ℕ) (time' : O' → ℕ) (X : Matrix O D ℝ) (Y : Matrix O' D' ℝ) {i j : ℕ}
    (h : i ≤ j) : (norm 2 (within time (Ico i j) X) * norm 4 (within time' (Ico i j) Y)) ^ 2 ≤
      product time time' X Y j - product time time' X Y i := by
  have h1 := square_split time X h
  have h2 := pow_le_pow_left₀ (norm_nonneg 4 _) (within_mono time' (show Ico i j ⊆ range j from
    fun l hl => mem_range.mpr (mem_Ico.mp hl).2) Y) 2
  have h3 := pow_le_pow_left₀ (norm_nonneg 4 _) (within_mono time' (range_subset_range.mpr h) Y) 2
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (norm 2 (within time (Ico i j) X)))
  have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (norm 2 (within time (range i) X)))
  rw [product, product, mul_pow, mul_pow, mul_pow, h1]
  linarith

theorem clock_nonneg (time : O → ℕ) (time' : O' → ℕ) (X : Matrix O D ℝ) (Y : Matrix O' D' ℝ) (j : ℕ) :
    0 ≤ clock time time' X Y j :=
  (sq_nonneg _).trans (segment_le time time' X Y (Nat.le_succ j))

theorem clock_sum (time : O → ℕ) (time' : O' → ℕ) (X : Matrix O D ℝ) (Y : Matrix O' D' ℝ) {i j : ℕ}
    (h : i ≤ j) : ∑ l ∈ Ico i j, clock time time' X Y l =
      product time time' X Y j - product time time' X Y i :=
  sum_Ico_sub (fun l => product time time' X Y l) h

theorem clock_total (time : O → ℕ) (time' : O' → ℕ) (X : Matrix O D ℝ) (Y : Matrix O' D' ℝ) (K : ℕ) :
    ∑ l ∈ range K, clock time time' X Y l ≤ (norm 2 X * norm 4 Y) ^ 2 := by
  have h1 := clock_sum time time' X Y (Nat.zero_le K)
  rw [← range_eq_Ico] at h1
  rw [h1]
  have h2 : 0 ≤ product time time' X Y 0 := sq_nonneg _
  have h3 : norm 2 (within time (range K) X) ≤ norm 2 X := Low.norm_two_le fun o x => by
    simp only [within, of_apply]
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have h4 : product time time' X Y K ≤ (norm 2 X * norm 4 Y) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg 2 _) (norm_nonneg 4 _))
      (mul_le_mul h3 (norm_within_le time' _ Y) (norm_nonneg 4 _) (norm_nonneg 2 _)) 2
  linarith

/-- The product on a segment without its last step. -/
theorem part_small {time : O → ℕ} {time' : O' → ℕ} {X : Matrix O D ℝ} {Y : Matrix O' D' ℝ} {f : ℕ → β}
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i e, i ≤ e → e ≤ K → f i = f e →
      ∑ l ∈ Ico i e, clock time time' X Y l ≤ δ) (b : β) :
    (norm 2 (within time (part K f b) X) * norm 4 (within time' (part K f b) Y)) ^ 2 ≤ δ := by
  rcases part_interval (K := K) (f := f) b with h1 | ⟨i,e,h1,h2,h3,h4⟩
  · have h2 : within time (part K f b) X = 0 := by
      rw [h1]
      refine Matrix.ext fun o x => ?_
      simp only [within, of_apply, notMem_empty, ite_false, Matrix.zero_apply]
    rw [h2, Schatten.norm_zero (by norm_num), zero_mul, zero_pow two_ne_zero]
    exact hδ
  · have h5 := segment_le time time' X Y h1
    rw [← clock_sum time time' X Y h1] at h5
    have h6 : norm 2 (within time (part K f b) X) ≤ norm 2 (within time (Ico i e) X) := by
      rw [← within_within time h4 X]
      refine Low.norm_two_le fun o x => ?_
      simp only [within, of_apply]
      split_ifs <;> simp
    refine (pow_le_pow_left₀ (mul_nonneg (norm_nonneg 2 _) (norm_nonneg 4 _)) (mul_le_mul h6
      (within_mono time' h4 Y) (norm_nonneg 4 _) (norm_nonneg 2 _)) 2).trans (h5.trans ?_)
    exact h i e h1 h2 h3

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
