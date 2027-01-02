module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Annulus

/-! Reconstruct all physical shells from the translated and rotated annular integrals. No summation bound or truncation is needed for these scalar equalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Room (tag)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Mark.Tree (nodes_join)
open Acceleration.Start.Transfer (shoot)
open Acceleration.Start
open Acceleration.Support (Carrier)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open Diamond (Gate Ready Natural)
open Network.Flow.Room (MarkAt)
variable {X Y : Finset Site} {u r : ℝ} {T : Tuning κ} {g : Gate F q}
open Transfer (Pair Values openValue)
variable {i j : Pair F} {W V P : Values}
    {d : Transfer.Vector F} {D : Transfer.Dual F}
open Transfer.Bulk (domain display mass ball site_input Size)
open Acceleration.Start.Local (region)
open Network.Volume (Space)
open Recovery.Letter.Restart.Symmetry (site)
open Stress.Fixed.Construction.Mesh.Root (embed)
open MeasureTheory
variable {y y' : Space} {b K : ℝ}
set_option maxHeartbeats 700000
open Room (bottom socket)
open Contact (leg entry)
open Address (report atPoint atMark)
open Network.Flow.Mark.Tree (mem_nodes)
open Acceleration.Support (Fiber slide)
variable {δ : ℝ}
open Room (tag Margins)
open Transfer.Shell (word integrand location density)
variable {ℓ : ℕ} {a : Wide} {i₀ i₁ : Item} {x₀ : Point 2}

variable (h : Room.Ample F T K) (hs : Contact.Setup F T u)
    (hw : Carrier F u r X w) (hv : Carrier F u r Y v)
    (hm : IsPoint w m) (hl : IsPoint v ℓ)
    (L g' : Table.Map ℕ)
    (d : Transfer.Vector F) (D : Transfer.Dual F)
    (a : Wide)

variable {R}

include h hs hw hm in
theorem halo_shift {z : Point 2} (hW : InOrder z F u r X W W)
    (hV : InOrder z F u r X V P) :
    Transfer.Shell.raw F T W V d D L g' (a,m,w) =
      Transfer.Shell.raw F T W P d D L g' (a,m,(displacement z).family w) := by
  rw [Transfer.Shell.raw,Transfer.Shell.raw]
  refine tsum_congr fun n => congrArg (F.ratio.val^n * g' n * ·) ?_
  exact (integral_congr_ae (Filter.Eventually.of_forall
    fun y => interval_shift h hs hw hm L d D a hW hV y n)).trans
      ((displacement z).transform_volume (fun y => integrand F T W P d D L
        (((a,m,(displacement z).family w),n),y)))

include h hs hw hv hm hl in
theorem halo_turn (he : (nodes w).image R.item = nodes v)
    (hi : leg v ℓ = R.item (leg w m))
    (hW : Covariant R F u r X Y W W)
    (hV : Covariant R F u r X Y V P)
    (hd : Turn.Column.uniform F d) (hD : Fixed F D R.turn) :
    Transfer.Shell.raw F T W V d D L g' (a,m,w) =
      polarity R.turn.2 w * Transfer.Shell.raw F T W P d D L g' (a,ℓ,v) := by
  rw [Transfer.Shell.raw,Transfer.Shell.raw,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [mul_left_comm (polarity ..)]
  exact congrArg (_ * ·) (R.measured _ _ _ fun y =>
    interval_turn h hs hw hv hm hl L d D a he hi hW hV hd hD y n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
