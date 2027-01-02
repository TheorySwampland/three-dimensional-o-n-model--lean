module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Husk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Contact
import Mathlib.Tactic.LinearCombination

/-! Contract the near point response against both magnetic colors before taking the rooted sum. -/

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

variable (H : Covariance M W) (R : Rigid)
    (hw : Room.ClearAt F w q) (hv : Room.ClearAt F v (R.sphere q))
    (he : (nodes w).image R.item = nodes v)

include H hw hv he
local notation "Y" => F.husks T M.zeroth M.zeroth_weight

theorem legs (b : Fin 2) (k : Fin d) :
    (∑ c, -((Y).form W (w,q,c) * M.near.form W (.inr c,b,k))) =
      polarity R.turn.2 w * R.turn.2.sign b *
        ∑ c, -((Y).form W (v,R.sphere q,c) * M.near.form W (.inr c,R.turn.2.perm b,k)) := by
  rw [mul_sum]
  refine Fintype.sum_equiv R.turn.2.perm _ _ fun c => ?_
  rw [H.husks R hw hv he c,H.near.leg R.turn c b k]
  linear_combination -(polarity R.turn.2 w * R.turn.2.sign b *
      (Y).form W (v,R.sphere q,R.turn.2.perm c) *
      M.near.form W (.inr (R.turn.2.perm c),R.turn.2.perm b,k)) * Rigid.sign_square R.turn c

theorem touch (b : Fin 2) (k : Fin d) :
    M.touch.form W ((w,q,b),k) = polarity R.turn.2 w * R.turn.2.sign b *
      M.touch.form W ((v,R.sphere q,R.turn.2.perm b),k) := by
  rw [contact M W H.ample,contact M W H.ample,H.halo R hw hv he b k,
    H.legs R hw hv he b k,H.tips R hw hv he b k,← mul_add,← mul_add,mul_assoc]

end Covariance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
