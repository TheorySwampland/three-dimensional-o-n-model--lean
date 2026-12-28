module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Operator

/-! The step-by-step path expansion with absolute holding times.
The remaining squared radius is the integration variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open Filter StatisticalMechanics Susceptibility.Average
open Current.Field.Trail (Weight Radius Column hold hold_mono hold_nonneg step step_apply step_sum full)
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

open Current.Field.Trail (cap)
open NonGaussian.Bridge.Sector (continuous_section)

def after (q : Radius V) (x : V) (t : ℝ) : Radius V := cap (Function.update q.val x t)

omit [Fintype V] in
theorem after_val (q : Radius V) (x : V) (t : ℝ) (ht : t ∈ Set.Icc 0 (q.val x)) :
    (after q x t).val = Function.update q.val x t := by
  have hu := NonGaussian.Bridge.Sector.update_nonneg q.property.1 x ht.1
  have hv := (NonGaussian.Bridge.Sector.update_le q.val x ht.2).trans q.property.2
  funext y
  exact (congrArg (max (0:ℝ)) (min_eq_right (hv y))).trans (max_eq_right (hu y))

theorem term_zero (i x : V) (A : V → ℤ) (q : Radius V) (F : Family V) :
    term R i 0 x A q F =
      if x = i then ∫ t in (0:ℝ)..q.val x, F A (after q x t) else 0 := by
  change source i F x A q = _
  rw [source_apply]
  split <;> rfl

theorem term_succ (i : V) (n : ℕ) (x : V) (A : V → ℤ) (q : Radius V) (F : Family V) :
    term R i (n+1) x A q F =
      ∑ y, R.base.jump x y * ∫ t in (0:ℝ)..q.val x,
        term R i n y A (after q x t) F +
        term R i n y (A + unit x - unit y) (after q x t) F := by
  change (move R ^ (n+1)) (source i F) x A q = _
  rw [pow_succ']
  change move R ((move R ^ n) (source i F)) x A q = _
  rw [move_apply,ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun y _ => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end
