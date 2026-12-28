module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Corridor
import Mathlib.Tactic.Positivity

/-! Specialize the uniform single-visit bound to the three
precision scales. Only the threshold may depend on the precision
multiplier of the moving shell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Origin

open Critical
open Budget.Plan (Regular)

variable {ν : Channel.State} (o : Origin ν)

theorem budgets (h : ∀ U : ℝ, 0 < U → Regular ν o.α o.C o.J U) :
    o.a.raw o.growth.free o.C o.d ∧ o.a.finite ν o.C o.d o.l ∧
      ∀ U : ℝ, 1 ≤ U → o.a.shell ν o.C U o.d.α := by
  have hs := slidingConstant_pos
  have hp := o.depth.trans (o.a.order.trans o.a.relative)
  refine ⟨o.a.raw_of_regular o.growth o.calibration o.mesh o.margin_le o.narrow
      (h _ (by norm_num)),
    o.a.finite_of_regular o.growth o.calibration o.finiteCover o.positive.le
      o.mesh o.margin_le o.narrow hp o.l (h _ (by positivity)),?_⟩
  intro U hU
  have ht := zero_lt_one.trans_le hU
  exact o.a.shell_of_regular o.growth o.calibration o.mesh o.margin_le o.narrow ht.le
    (h _ (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Origin
