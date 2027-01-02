module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Leaf
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Husk

/-! Transport the actual inner stem, retaining the full low template and allowing repeated node sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Finset Network Network.Flow
open Mark.Tree (nodes nodes_join)
open Mark.Orbit (polarity)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {T : Tuning κ} {o : F.Tables} {d : ℕ}
    {M : Motor F T d o} {W : Flow.Family → ℝ}
    {w v : Flow.Family} {q : Flow.Sphere}
    {i j : Fin F.ends.count}

set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

namespace Covariance

variable (H : Covariance M W)

include H

theorem stems (R : Rigid) (hw : Room.ClearAt F w q)
    (hv : Room.ClearAt F v (R.sphere q))
    (he : (nodes w).image R.item = nodes v) (c : Fin 2)
    (h : (nodes (F.lowWord i)).image (Cube.item R.turn) = nodes (F.lowWord j)) :
    (F.stems T i M.first M.first_weight).form W (w,q,c) =
      polarity R.turn.2 w * polarity R.turn.2 (F.lowWord i) *
        (F.stems T j M.first M.first_weight).form W (v,R.sphere q,R.turn.2.perm c) := by
  unfold Frame.stems
  refine Tally.count _ _ ?_ ?_ _ ?_
  · exact fun n => Weight.trim_eq (H.ample.stem_price H.fit w q c i n)
  · exact fun n => Weight.trim_eq (H.ample.stem_price H.fit v (R.sphere q) (R.turn.2.perm c) j n)
  intro n
  rw [← stem_sign F T R.turn i w q c n]
  exact H.value R (H.ample.stem_proper H.fit H.placement hw c i n)
    (H.ample.stem_proper H.fit H.placement hv (R.turn.2.perm c) j n)
    (stem_move R T he q c n h)

theorem stems_equal (hw : Room.ClearAt F w q) (c : Fin 2)
    (h : nodes (F.lowWord i) = nodes (F.lowWord j)) :
    (F.stems T i M.first M.first_weight).form W (w,q,c) =
      (F.stems T j M.first M.first_weight).form W (w,q,c) := by
  have hh := H.stems (Rigid.turning 1) hw (v := w) (by rw [fixed]; exact hw)
    (by rw [still,image_id]) c ((fixed_nodes _).trans h)
  rw [fixed,show (Rigid.turning 1).turn = 1 from rfl,sign_one,sign_one,one_mul,one_mul] at hh
  exact hh

end Covariance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
