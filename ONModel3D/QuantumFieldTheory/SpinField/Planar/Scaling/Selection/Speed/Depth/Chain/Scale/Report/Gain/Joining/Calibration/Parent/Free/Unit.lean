module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Attach

/-! The product on the empty occupied set is the vacuum point,
independently of the entire activity family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free

open Network Network.Flow Acceleration Finset
open Support (Space Fiber)
open Precision.Raise (occupied active)
open Cluster (Scheme)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ : ℝ} {n m : ℕ}
    (g : Scheme F u r H δ m n) (η : Wide)
    (d : Entries A F (r*(1/2+δ)) r)

omit [Fintype A] in
theorem unit :
    active g η (packet H) d (empty A H) =
      Support.point η (Support.unit F (r*(1/2+δ)) r (Register.support ∅)) := by
  let L := Precision.Raise.occupied g (packet H)
  let w : ∀ i, Fiber F (r*(1/2+δ)) r (Cluster.site (packet H) i) := fun i => Fin.elim0 i
  change L.product η g.protect (g.room.trans_lt g.small) _ = _
  rw [show (fun i => d (Cluster.site (packet H) i) (empty A H i)) =
    (fun i => Support.point η (w i)) from funext fun i => Fin.elim0 i,L.product_point]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free
end
