module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint.Top

/-! Vacuum and exterior chains rotate without introducing new signs. -/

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

theorem vacant_nodes (n : ℕ)
    (he : (nodes (F.topWord i unit.2)).image (Cube.item g) = nodes (F.topWord j unit.2)) :
    (nodes (F.vacantChain i n)).image (Cube.item g) = nodes (F.vacantChain j n) := by
  rw [Frame.vacantChain_eq,Frame.vacantChain_eq,nodes_join,nodes_join,
    image_union,top_nodes _ he]
  exact congrArg (· ∪ nodes (F.topWord j (F.summit unit.2 n))) (ring_nodes g unit.2 n)

theorem vacant_sign (g : Group3) (F : Frame κ) (i : Fin F.ends.count) (n : ℕ) :
    polarity g.2 (F.vacantChain i n) = polarity g.2 (F.topWord i unit.2) := by
  rw [Frame.vacantChain_eq,polarity_join,ring_sign,one_mul,top_sign]

theorem core_eq (F : Frame κ) (i : Fin F.ends.count) (n : ℕ) :
    F.core' i (unit,n) = Flow.join (F.lowWord i) (Flow.ring (0,(resize F.ratio unit).2) n) :=
  rfl

theorem core_nodes (n : ℕ)
    (he : (nodes (F.lowWord i)).image (Cube.item g) = nodes (F.lowWord j)) :
    (nodes (F.core' i (unit,n))).image (Cube.item g) = nodes (F.core' j (unit,n)) := by
  rw [core_eq,core_eq,nodes_join,nodes_join,image_union,he,ring_nodes]

theorem core_sign (g : Group3) (F : Frame κ) (i : Fin F.ends.count) (n : ℕ) :
    polarity g.2 (F.core' i (unit,n)) = polarity g.2 (F.lowWord i) := by
  rw [core_eq,polarity_join,ring_sign,mul_one]

theorem core_empty (g : Group3) (h : (F.core' i (unit,n)).1 = 0) :
    polarity g.2 (F.lowWord i) = 1 := by
  rw [← core_sign g F i n]
  refine prod_eq_one fun j _ => ?_
  exact (Nat.ne_of_gt (Fin.pos j) h).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint
end
