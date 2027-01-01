module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Chain

/-! The new outer chain and the inherited occurrences have exact
physical locations, endpoints and hole radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Arm

variable {v w : Space} {a : Spacing} {g : Graph}

variable (w) (hw : Anchor w) (a) (n) (g)

theorem head : (grow w hw a (n+1) g).point (0 : Fin (g.word.1+1)) = w := by
  change Atlas.chart (prepend hw.pole g.pole 0) (prepend (shell hw.center a n) g.word.2 0).center = _
  rw [cons_zero,cons_zero]
  exact hw.point

theorem first :
    (grow w hw a (n+1) g).initialScale (0 : Fin (g.word.1+1)) = hw.factor*a.val := by
  change Atlas.unit (prepend (shell hw.center a n) g.word.2 0).center *
    (prepend (shell hw.center a n) g.word.2 0).first = _
  rw [cons_zero]
  rfl

theorem last (B : ℝ) :
    (grow w hw a (n+1) g).finalScale B (0 : Fin (g.word.1+1)) = hw.factor*(a.val*B^n) := by
  change Atlas.unit (prepend (shell hw.center a n) g.word.2 0).center *
    (prepend (shell hw.center a n) g.word.2 0).last B = _
  rw [cons_zero]
  rfl

theorem hole (D : ℝ) :
    (grow w hw a (n+1) g).holeScale D (0 : Fin (g.word.1+1)) = hw.factor*(a.val/D) := by
  change Atlas.unit (prepend (shell hw.center a n) g.word.2 0).center *
    (prepend (shell hw.center a n) g.word.2 0).hole D = _
  rw [cons_zero]
  rfl

variable (i : Fin g.word.1)

theorem next_item : (grow w hw a (n+1) g).word.2 i.succ = g.word.2 i :=
  cons_succ (shell hw.center a n) g.word.2 i

theorem next_pole : (grow w hw a (n+1) g).pole i.succ = g.pole i :=
  cons_succ hw.pole g.pole i

theorem next_point : (grow w hw a (n+1) g).point i.succ = g.point i := by
  rw [Graph.point,next_pole,next_item]
  rfl

theorem next_initial : (grow w hw a (n+1) g).initialScale i.succ = g.initialScale i := by
  rw [Graph.initialScale,next_item]
  rfl

theorem next_final (B : ℝ) : (grow w hw a (n+1) g).finalScale B i.succ = g.finalScale B i := by
  rw [Graph.finalScale,next_item]
  rfl

theorem next_hole (D : ℝ) : (grow w hw a (n+1) g).holeScale D i.succ = g.holeScale D i := by
  rw [Graph.holeScale,next_item]
  rfl

end Arm


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
