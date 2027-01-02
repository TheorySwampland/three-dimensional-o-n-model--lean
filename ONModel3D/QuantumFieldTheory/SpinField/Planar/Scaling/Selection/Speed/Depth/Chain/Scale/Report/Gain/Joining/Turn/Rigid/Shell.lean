module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Measure

/-! The actual shell criterion and the first-radius data refer to the same physical point after transport. -/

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

theorem shell_domain (F : Frame κ) (T : Tuning κ) (n : ℕ) (y : Point 2)
    (he : leg v ℓ = R.item (leg w m)) :
    ((entry m w,n),y) ∈ F.shells T ↔ ((entry ℓ v,n),R.point y) ∈ F.shells T := by
  simp only [Frame.shells,Set.mem_ofPred_eq,Contact.entry,Flow.root,he,R.center,R.scale_of,R.gap]
  rfl

theorem shell_image (F : Frame κ) (T : Tuning κ) (n : ℕ)
    (hm : IsPoint w m) (hl : leg v ℓ = R.item (leg w m))
    (he : (nodes w).image R.item = nodes v) :
    (nodes (F.husk T (entry m w,n))).image R.item = nodes (F.husk T (entry ℓ v,n)) := by
  rw [Contact.entry,Contact.entry,hl]
  exact R.husk_nodes F T n hm.2 he

theorem shell_label (F : Frame κ) (T : Tuning κ) (n : ℕ)
    (hm : IsPoint w m) :
    (F.husk T (entry m (R.family w),n)) = R.family (F.husk T (entry m w,n)) := by
  rw [Contact.entry,Contact.entry,R.leg_item hm]
  exact (R.husk F T w n hm.2).symm

theorem shell_sign (g : Group3) (hf : Fit F)
    (hw : Legal F.protect F.ratio.val w.2) (hm : IsPoint w m) (T : Tuning κ) (n : ℕ) :
    polarity g.2 (F.husk T (entry m w,n)) = polarity g.2 w :=
  husk_sign g hf hw (mem_filter.mpr ⟨leg_mem hm,hm.2⟩) T n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
