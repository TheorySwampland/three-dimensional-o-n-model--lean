module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.View
import Mathlib.Tactic.FinCases

/-! Read the same patch in opposite charts with horizontal
supports permitted in both. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn

open Real Metric Set Biarc Pivot Pivot.Patch

variable {f : Frame} {r : ℝ}

structure Area (p : Patch) (f : Frame) (r : ℝ) : Prop where
  floor : View p.floor f r
  roof : View p.roof f r
  left : View p.left f r
  right : View p.right f r

variable {p : Patch} (h : Area p f r)
include h

theorem Area.good : ∀ i, Turn.Support (p.plain f i) r := by
  intro i
  fin_cases i
  · exact h.floor.good
  · exact h.roof.good
  · exact h.left.good
  exact h.right.good

theorem Area.good_inverted : ∀ i, Turn.Support (p.inverted f i) r := by
  intro i
  fin_cases i
  · exact h.floor.opposite.good
  · exact h.roof.opposite.good
  · exact h.left.opposite.good
  exact h.right.opposite.good

theorem Area.direct : Curve.Pattern (p.plain f) (chart f ⁻¹' p.below) := by
  rw [below,preimage_union,preimage_inter,preimage_inter,h.floor.lower,h.roof.lower,
    h.left.lower,h.right.lower]
  exact .sup (.leaf 0) (.inf (.leaf 1) (.inf (.leaf 2) (.leaf 3)))

theorem Area.inverse : Curve.Pattern (p.inverted f) (chart (opposite f) ⁻¹' p.above) := by
  rw [above,preimage_inter,preimage_union,preimage_union,h.floor.opposite.lower,
    h.roof.opposite.lower,h.left.opposite.lower,h.right.opposite.lower]
  exact .inf (.leaf 0) (.sup (.leaf 1) (.sup (.leaf 2) (.leaf 3)))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn
end
