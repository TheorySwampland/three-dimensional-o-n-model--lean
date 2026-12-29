module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Board
import Mathlib.Tactic.Ring

/-! Separate a square into two copies of its lower triangle.
Only diagonal columns receive half of their longitudinal weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle.Corner

variable (m : ℕ+) {C : Type}

def column (V : C → ℝ) (q : Field m C) : ℝ :=
  ∏ i, ∏ j, if j < i then V (q i j) else if j = i then Real.sqrt (V (q i j)) else 1

def down (B : C → C → ℝ) (q : Field m C) : ℝ :=
  ∏ i, ∏ j, if i.val+1 < m.val ∧ j ≤ i then B (q i j) (q (i+1) j) else 1

def across (B : C → C → ℝ) (q : Field m C) : ℝ :=
  ∏ i, ∏ j, if i.val+1 < m.val ∧ i < j then B (q j i) (q j (i+1)) else 1

def weight (V : C → ℝ) (B : C → C → ℝ) (q : Field m C) : ℝ :=
  column m V q * down m B q * across m B q

theorem column_pair (V : C → ℝ) (hV : ∀ x, 0 ≤ V x) (q : Field m C) :
    column m V q * column m V (turn m q) = ∏ i, ∏ j, V (q i j) := by
  unfold column
  conv_lhs => rhs; rw [Finset.prod_comm]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with h | h | h
  · simp [h,h.not_gt,h.ne']
  · subst j
    simp [turn,Real.mul_self_sqrt (hV _)]
  simp [turn,h,h.not_gt,h.ne']

theorem seam_pair (B : C → C → ℝ) (q : Field m C) :
    down m B q * across m B (turn m q) = through m B q := by
  unfold down across through
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j ≤ i
  · simp [h,not_lt.mpr h]
  simp [turn,h,lt_of_not_ge h]

theorem weight_pair (V : C → ℝ) (B : C → C → ℝ) (hV : ∀ x, 0 ≤ V x) (q : Field m C) :
    weight m V B q * weight m V B (turn m q) = bulk m V B q := by
  unfold weight bulk
  rw [← column_pair m V hV,← seam_pair,← seam_pair]
  have ht : turn m (turn m q) = q := rfl
  rw [ht]
  ring

theorem weight_congr (V : C → ℝ) (B : C → C → ℝ) {q r : Field m C}
    (h : ∀ i j, j ≤ i → q i j = r i j) :
    weight m V B q = weight m V B r := by
  unfold weight column down across
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    split_ifs with h₁ h₂
    · rw [h i j h₁.le]
    · rw [h i j h₂.le]
    rfl
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    split_ifs with h₁
    · have hi : i ≤ i+1 := Fin.le_def.mpr (by rw [Fin.val_add_one_of_lt' h₁.1]; omega)
      rw [h i j h₁.2,h (i+1) j (h₁.2.trans hi)]
    rfl
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs with h₁
  · have hi : i+1 ≤ j := Fin.le_def.mpr (by
      rw [Fin.val_add_one_of_lt' h₁.1]
      exact h₁.2)
    rw [h j i h₁.2.le,h j (i+1) hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle.Corner
end
