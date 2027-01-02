module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Exterior

/-! Transport the occupied exterior and the unoccupied shell series, retaining the zeroth shell in both. -/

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

open MeasureTheory
open Network.Flow.Frame (wrap measurable_wrap shellsOnly measurable_shellsOnly)
variable (H : Covariance M W) (R : Rigid)
    (hw : Room.Enclosure F w q) (hv : Room.Enclosure F v (R.sphere q))
    (he : (nodes w).image R.item = nodes v)

include H hw hv

include he in
theorem wrapped (k : Fin d) :
    let X := F.exterior T M.density M.density_weight (F.flat o) rfl
      wrap measurable_wrap Prod.snd measurable_snd 0 F.hulled
    X.form W ((w,q),k) = polarity R.turn.2 w * X.form W ((v,R.sphere q),k) := by
  refine H.exterior R hw hv wrap measurable_wrap F.hulled _ k
    (fun a => H.ample.wrap_price H.fit a.1 a.2)
    (fun h => H.ample.wrap_region H.fit H.placement h) ?_ ?_ ?_
  · intro n
    simp only [wrap,nodes_join,image_union,he]
    rw [← R.node_image,R.ring]
  · intro n
    rw [wrap,polarity_join,Rigid.ring_sign,mul_one]
  exact fun n _ hy => (Room.beyond_zero hy).avoids H.ample.margins H.fit (hw.local_at H.fit n)

theorem bare (k : Fin d) :
    let X := F.exterior T M.density M.density_weight (F.flat o) rfl
      shellsOnly measurable_shellsOnly Prod.snd measurable_snd 0 Weight.one
    X.form W ((w,q),k) = X.form W ((v,R.sphere q),k) := by
  intro X
  rw [← one_mul (X.form W ((v,R.sphere q),k))]
  refine H.exterior R hw hv shellsOnly measurable_shellsOnly Weight.one 1 k
    (fun a => H.ample.shells_price H.fit a.2)
    (fun {_ _} h => H.ample.shells_region H.fit H.placement h.power _) ?_
    (fun n => Rigid.ring_sign _ _ n) (fun n y _ => Room.avoid_ring F T q n y)
  intro n
  simp only [shellsOnly]
  rw [← R.node_image,R.ring]

end Covariance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
