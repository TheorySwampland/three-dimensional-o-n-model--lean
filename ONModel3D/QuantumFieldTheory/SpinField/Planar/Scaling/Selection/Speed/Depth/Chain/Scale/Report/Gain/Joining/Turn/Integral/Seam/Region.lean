module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Window

/-! The opposite region is transported with all its tip exclusions. Their index order is irrelevant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Network Network.Flow
open Mark.Tree (nodes)
open Motor (capped word tip opposite)
open QFTInfra.Foundation (Point)
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {i j : Fin F.ends.count}

theorem region (R : Rigid) (hf : Fit F) (T : Tuning κ) (w v : Flow.Family)
    (q : Flow.Sphere) (h : (nodes (F.topWord i Frame.unit.2)).image (Cube.item R.turn) =
      nodes (F.topWord j Frame.unit.2)) (y : Point 2) :
    ((w,q),y) ∈ opposite F T true i ↔ ((v,R.sphere q),R.point y) ∈ opposite F T true j := by
  obtain ⟨e,hh⟩ := positions R h hf w v q
  let B := fun (z : Point 2) (a : Item) => F.pit T (a.center,a.scaleOf) ≤ QFTInfra.Foundation.radius (z - a.center)
  have h₁ (a : Item) : B (R.point y) (R.item a) ↔ B y a := by
    simp only [B,R.center,R.scale_of,R.gap,Frame.pit,resize]
  have h₂ : (∀ a, B y (tip F true i a (w,q))) ↔
      (∀ a, B (R.point y) (tip F true j a (v,R.sphere q))) := by
    constructor
    · intro hy a
      obtain ⟨b,rfl⟩ := e.surjective a
      rw [← hh b,h₁]
      exact hy b
    intro hy a
    rw [← h₁,hh]
    exact hy _
  change (_ ∧ (∀ a, B y (tip F true i a (w,q)))) ↔
    (_ ∧ (∀ a, B (R.point y) (tip F true j a (v,R.sphere q))))
  refine and_congr ?_ h₂
  simp only [Rigid.sphere,R.gap,Motor.hull,resize]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
