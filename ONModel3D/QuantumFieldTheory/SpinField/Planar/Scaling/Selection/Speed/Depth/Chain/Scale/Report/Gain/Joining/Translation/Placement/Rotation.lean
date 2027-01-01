module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Symmetry.Cell

/-! Rotate the facet chart, its inverse and the translation into the individual sensor ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

variable {μ : FieldLaw 2} {Z : Finset Site} {m N : ℕ} {i : Site}

open Spherical.Atlas
variable {s : Resolution} {z x : Point 2} {i : Fin (s.count m)} {d : Spacing} {c ε : ℝ}

variable {Δ : ℝ} {j : Fin (s.count m)}
    {v w : Cell μ U (Recovery.Smooth.Exterior.outside (margin m))}
    {q n : ℕ} {L : Finset Index} {y y' : Site} {a : Spacing}

open Recovery.Letter.Restart.Symmetry (Group3 point point_linear)
variable {π : Rotation}

theorem rotate_change (π : Rotation) (u : Space) (p : Point 2) :
    change (turn π u) north (point π p) = point π (change u north p) := by
  rw [change,change,turn_chart,← turn_coord π north,turn_north]

theorem rotate_normal (h : number (s.width m) i = Spherical.Atlas.Cell.turn π (number _ j)) :
    s.normal m i = turn π (s.normal m j) := by
  rw [Resolution.normal,h,Spherical.Atlas.Cell.normal_turn]
  rfl

theorem rotate_local (h : number (s.width m) i = Spherical.Atlas.Cell.turn π (number _ j)) :
    s.localPoint m i probe (point π x) = point π (s.localPoint m j probe x) := by
  have hc : s.center m i = turn π (s.center m j) := by
    rw [Resolution.center,h,Spherical.Atlas.Cell.center_turn]
    rfl
  have ho : s.offset m i = point π (s.offset m j) := by
    rw [Resolution.offset,rotate_normal h,hc,turn_coord]
    rfl
  change (s.pitch m probe).val • point_linear π x + s.offset m i =
    point_linear π ((s.pitch m probe).val • x + s.offset m j)
  rw [map_add,map_smul,ho]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
