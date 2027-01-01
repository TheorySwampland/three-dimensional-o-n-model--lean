module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Correspond

/-! Match the position and the test amplitude after translating back from the common spherical origin. -/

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

theorem rotated (G : Group3)
    (h : number (s.width m) i = Spherical.Atlas.Cell.turn G.1 (number _ j)) :
    Correspond G G (project s m i d origin) (project s m j d origin)
      (amplitude s m i d Δ) (amplitude s m j d Δ) := by
  refine ⟨rfl,fun y _ => ?_,fun y _ => ?_⟩
  · change project s m i d origin (point G.1 y) = point_linear G.1 (project s m j d origin y)
    rw [project,project,Resolution.site,Resolution.site,add_sub_cancel_right,add_sub_cancel_right,
      rotate_local h,rotate_normal h,rotate_change,map_smul]
    rfl
  change amplitude s m i d Δ (point G.1 y) = amplitude s m j d Δ y
  rw [amplitude,amplitude,Resolution.scaleAt,Resolution.scaleAt,
    rotate_local h,rotate_normal h,quotient,quotient,rotate_change,point_unit,point_unit]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
