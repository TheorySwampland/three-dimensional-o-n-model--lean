module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Tally.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Regroup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Husk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Enclosure

/-! Read the transformed endpoint chains on the measured table, including the infinite point and crest series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint

open Finset Network Network.Flow
open Mark.Tree (nodes nodes_join)
open Mark.Orbit (polarity)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Network.Flow.Frame (unit)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {g : Group3}
    {i j : Fin F.ends.count} {a : Spacing} {n : ℕ}

open Scaling.Selection.Letter.Period.Magnetic.Initial
open Room (Proper)
variable {W : Flow.Family → ℝ} {o : F.Tables}
    (hp : Slot.Placement F (1/3)) (hf : Fit F)
    (hq : F.Paid T F.bound) (ha : Room.Ample F T F.bound)
    (hi : Place.Invariant F W) (ht : Cube.Preserves F W)

theorem unit_power (F : Frame κ) : ∃ p : ℤ, unit.2.val = F.period^p := ⟨0,(zpow_zero _).symm⟩

include hi ht

theorem raw {w v : Flow.Family} (hw : Proper F w) (hv : Proper F v)
    (he : (nodes w).image (Cube.item g) = nodes v) :
    W w = polarity g.2 w * W v := by
  rw [ht g w hw.legal hw.tuned]
  refine congrArg (_ * ·) (hi unit _ _ ⟨Cube.legal g hw.legal,Cube.tuned g hw.tuned⟩
    ⟨hv.legal,hv.tuned⟩ ?_)
  rw [Letter.Period.Magnetic.Recovery.Seed.unit_act,image_id,Cube.nodes,he]

include hp hf hq

include ha in
theorem point (G : F.Quantity o ℕ) (hG : G.weight = Weight.one)
    (he : (nodes (F.topWord i unit.2)).image (Cube.item g) = nodes (F.topWord j unit.2))
    (c : Fin 2) :
    (F.husks T G hG).form W (F.sample T i c) = polarity g.2 (F.topWord i unit.2) *
      g.2.sign c * (F.husks T G hG).form W (F.sample T j (g.2.perm c)) := by
  apply Tally.point hq G hG
  intro n
  have hh (k : Fin F.ends.count) (b : Fin 2) : Proper F (F.pointChain T k b n) :=
    ha.margins.husk_proper hf (ha.margins.sample hf hp k b) b n
  rw [raw hi ht (hh i c) (hh j (g.2.perm c)) (point_nodes T c n he),point_sign]

theorem crown (o : F.Tables)
    (he : (nodes (F.topWord i unit.2)).image (Cube.item g) = nodes (F.topWord j unit.2)) :
    (F.crest o i false).form W (vacant,unit) =
      polarity g.2 (F.topWord i unit.2) * (F.crest o j false).form W (vacant,unit) := by
  apply Tally.crown hq o
  intro n
  have hh (k : Fin F.ends.count) : Proper F (F.vacantChain k n) :=
    Room.crown_proper hf hp (unit_power F) vacant k n
  rw [raw hi ht (hh i) (hh j) (vacant_nodes n he),vacant_sign]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint
end
