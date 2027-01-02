module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Away
import Mathlib.Tactic.Ring

/-! The physical template response transforms with the sign of each input word. The identity specializes to every repeated endpoint label. -/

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

open Motor (capped word hull)
variable (H : Covariance M W)
include H

theorem side (R : Rigid) (hw : Room.Pane F true w q)
    (hv : Room.Pane F true v (R.sphere q)) (he : (nodes w).image R.item = nodes v)
    (i j : Fin F.ends.count) (k : Fin d)
    (h : (nodes (F.topWord i Frame.unit.2)).image (Cube.item R.turn) =
      nodes (F.topWord j Frame.unit.2)) :
    (M.side true i).form W ((w,q),k) = polarity R.turn.2 w *
      polarity R.turn.2 (F.topWord i Frame.unit.2) *
        (M.side true j).form W ((v,R.sphere q),k) := by
  have hz : (word F true i).size = (word F true j).size := by
    obtain ⟨e,_⟩ := positions R h H.fit w v q
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  have hn := cap R h he q
  have h₁ := H.value R (hw.close H.fit H.placement i) (hv.close H.fit H.placement j) hn
  have h₂ := H.away R (hw.enclose H.ample.margins H.fit H.placement i)
    (hv.enclose H.ample.margins H.fit H.placement j) hn k
  rw [cap_sign] at h₁ h₂
  have hh : R.sphere (hull F T q) = hull F T (R.sphere q) := rfl
  rw [hh] at h₂
  rw [expansion M W H.ample H.fit H.placement hw,expansion M W H.ample H.fit H.placement hv,
    H.volume_eq R hw hv he h k,h₁,h₂,H.endpoints R hw hv he h k,hz]
  ring

theorem sides : Sides M W := by
  refine ⟨fun R {_ _ _} => H.side R,?_⟩
  intro w q hw i j k h
  have hs := H.side (Rigid.turning 1) hw (v := w) (by rw [fixed]; exact hw)
    (by rw [still,image_id]) i j k ((fixed_nodes _).trans h)
  rw [fixed,show (Rigid.turning 1).turn = 1 from rfl,sign_one,sign_one,one_mul,one_mul] at hs
  exact hs

end Covariance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
