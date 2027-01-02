module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip.Part

/-! A retained chain keeps its original pole and the exact two physical end scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip

open Network Network.Flow
open Network.Flow.Mark (Book)
open Critical (Spacing)
open Spherical
open Spherical.Mixed (Graph)
open scoped Classical

variable {κ : Type} {F : Frame κ}
    {B : Spacing} {a b c d : ℕ} {t : Item} {D : ℝ}

set_option maxHeartbeats 700000


def piece (B : Spacing) (g : Graph) (i : Fin g.word.1) (a b : ℕ) : Graph :=
  Graph.single (g.pole i) (g.unit i) ⟨1,fun _ => part B (g.word.2 i) a b⟩

variable (B : Spacing) (g : Graph) (i : Fin g.word.1)
local notation "q" => piece B g i a b

theorem point (a b : ℕ) : (piece B g i a b).point (0 : Fin 1) = g.point i := by
  change Atlas.chart (g.pole i) (part B (g.word.2 i) a b).center = _
  rw [center,Graph.point]

theorem initial (a b : ℕ) :
    (piece B g i a b).initialScale (0 : Fin 1) = g.initialScale i * B.val^a := by
  change Atlas.unit (part B (g.word.2 i) a b).center * (part B (g.word.2 i) a b).first = _
  rw [center,first,← mul_assoc,Graph.initialScale]

theorem final (h : a < b) :
    (q).finalScale B.val (0 : Fin 1) = g.initialScale i * B.val^(b-1) := by
  change Atlas.unit (part B (g.word.2 i) a b).center * (part B (g.word.2 i) a b).last B.val = _
  rw [center,last B _ h,← mul_assoc,Graph.initialScale]

theorem cavity (D : ℝ) (a b : ℕ) :
    (piece B g i a b).holeScale D (0 : Fin 1) = g.initialScale i * B.val^a / D := by
  change Atlas.unit (part B (g.word.2 i) a b).center * (part B (g.word.2 i) a b).hole D = _
  rw [center,hole,← mul_div_assoc,← mul_assoc,Graph.initialScale]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip
end
