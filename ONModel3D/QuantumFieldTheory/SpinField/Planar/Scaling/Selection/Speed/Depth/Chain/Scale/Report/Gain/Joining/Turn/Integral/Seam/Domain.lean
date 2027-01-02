module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Domain

/-! A rigid motion transports both the large hull and all excluded magnetic balls in the bulk readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Network Network.Flow
open Mark.Tree (nodes)
open QFTInfra.Foundation (Point)
open Acceleration.Start.Transfer.Bulk (domain)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family}

theorem bulk_mem (w : Flow.Family) (q : Flow.Sphere) (y : Point 2) :
    ((w,q),y) ∈ F.bulkSet T ↔
      QFTInfra.Foundation.radius (y-q.1) < q.2.val * F.period ^ T.hollow ∧
        (w,WithLp.toLp 2 y) ∈ domain F T := by
  constructor
  · intro h
    refine ⟨h.1,?_,h.2⟩
    change QFTInfra.Foundation.radius (y-y) < Frame.unit.2.val * F.period ^ T.hollow
    rw [Room.radial_zero]
    exact mul_pos Frame.unit.2.property (pow_pos F.period_pos _)
  exact fun h => ⟨h.1,h.2.2⟩

theorem bulk_move (R : Rigid) (F : Frame κ) (T : Tuning κ)
    (he : (nodes w).image R.item = nodes v) (q : Flow.Sphere) (y : Point 2) :
    ((w,q),y) ∈ F.bulkSet T ↔ ((v,R.sphere q),R.point y) ∈ F.bulkSet T := by
  rw [bulk_mem,bulk_mem]
  apply and_congr
  · simp only [Rigid.sphere,R.gap]
  exact R.volume_domain F T he rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
