module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Transport

/-! Transport the shell density and its ordered response on the same radial annulus, for each value of the refinement index. -/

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

include h hs hw hm in
theorem interval_shift {z : Point 2} (hW : InOrder z F u r X W W)
    (hV : InOrder z F u r X V P) (y : Point 2) (n : ℕ) :
    integrand F T W V d D L (((a,m,w),n),y) = integrand F T W P d D L
      (((a,m,(displacement z).family w),n),(displacement z).point y) := by
  let R := displacement z
  change _ = integrand F T W P d D L (((a,m,R.family w),n),R.point y)
  have he : (((a,m,w),n),y) ∈ Transfer.Shell.domain F T ↔
      (((a,m,R.family w),n),R.point y) ∈ Transfer.Shell.domain F T :=
    R.shell_domain F T n y (R.leg_item hm)
  by_cases hy : (((a,m,w),n),y) ∈ Transfer.Shell.domain F T
  · have hk := Passage.halo_input h hs.fit hs.templates hs.small hw hm
      (show ((entry m w,n),y) ∈ F.shells T from hy)
    have hi := local_ordered hs hW hV d D L hk
    rw [integrand,integrand,density,density,Set.indicator_of_mem hy,Set.indicator_of_mem (he.mp hy)]
    have hq := R.around F T.fine (R.node_image (F.husk T (entry m w,n))).symm y
    simp only [location,word,Transfer.Shell.root,R.shell_label F T n hm,hq]
    exact congrArg (_ * ·) hi
  simp only [integrand,density,Set.indicator_of_notMem hy,
    Set.indicator_of_notMem (mt he.mpr hy),zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
