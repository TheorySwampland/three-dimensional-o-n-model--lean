module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pointwise block decay on the periodic quotient, using the image
of a box to measure distance. See continuity/cut.md, lines 115–125,
and os/vector/endpoint.md, line 15. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open QuantumFieldTheory.SpinField.Critical

theorem periodic_decay (N : ℕ+) {β : ℝ} (hb : 0 ≤ β) (L : Side) (r : ℕ)
    (hc : ∀ y ∈ outside L r, (N:ℝ) * pair N β (project L) 0 y ≤
      β * Real.exp 2 * ∑ e ∈ Cut.crossing (box r),
        Cut.edgeSum (torusState N β (project L)) 0 e * edge N β L y e)
    (m : ℕ) {y : Cube L} (hy : y ∈ outside L (m*(r+1))) :
    pair N β (project L) 0 y ≤ Cut.ratio β (torusState N β (project L)) r ^ m := by
  induction m generalizing y with
  | zero =>
    obtain ⟨x,rfl⟩ := project_surjective L y
    rw [pow_zero, ← pair_eq]
    exact (le_abs_self _).trans (abs_spinTwoPoint_le_one _ _)
  | succ m ih =>
    rw [Nat.succ_mul] at hy
    have ho : y ∈ outside L r := outside_anti L (by omega) hy
    let D := Cut.ratio β (torusState N β (project L)) r ^ m
    have hd (x : Site) (hx : x ∈ box (r+1)) :
        pair N β (project L) 0 (project L x - y) ≤ D := ih (translated_outside hx hy)
    rw [pow_succ']
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
    refine (hc y ho).trans ?_
    calc
      _ ≤ β * Real.exp 2 * ∑ e ∈ Cut.crossing (box r),
          Cut.edgeSum (torusState N β (project L)) 0 e * (D+D) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he => ?_) (by positivity)
        obtain ⟨h₁,h₂⟩ := Cut.crossing_ends he
        have hp := (positive_torus N hb (project L)).twoPoint_nonneg
        exact mul_le_mul_of_nonneg_left (add_le_add (hd _ h₁) (hd _ h₂))
          (add_nonneg (hp _) (hp _))
      _ = _ := by
        change _ = (N:ℝ) * (Cut.ratio β (torusState N β (project L)) r * D)
        rw [← Finset.sum_mul, Cut.ratio, Cut.mass]
        field_simp
        ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
