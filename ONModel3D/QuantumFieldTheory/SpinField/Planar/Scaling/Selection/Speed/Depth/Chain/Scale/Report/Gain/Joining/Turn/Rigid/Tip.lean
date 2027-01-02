module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Displacement

/-! At a translated physical contact the full old diagram and its new end word are shifted together. The selected colour is unchanged. -/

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
variable (z : Point 2)
local notation "L₀" => displacement z

theorem shifted_color (i : Item) : ((L₀).item i).color = i.color := by
  rw [shifted_item]
  cases i <;> rfl

theorem shifted_segment (T : Tuning κ) (i : Contact.End F) (n : ℕ) (q : Flow.Sphere) :
    (L₀).family (Contact.segment F T i q n) =
      Contact.segment F T i ((L₀).sphere q) n := by
  rw [Contact.segment,Contact.segment,(L₀).join,(L₀).ring]
  cases i with
  | inl i => rfl
  | inr i =>
    rw [Contact.endWord,Contact.endWord,shifted_pattern]
    rfl

theorem shifted_edit (h : Room.Margins F T) (i : Contact.End F)
    (n : ℕ) (w : Flow.Family) (x : Item) :
    (L₀).family (edit F T i n w x) = edit F T i n ((L₀).family w) ((L₀).item x) := by
  rw [edit,edit,Contact.output_eq h,Contact.output_eq h,(L₀).join]
  change Flow.join ((L₀).family (sift Differs x w))
      ((L₀).family (Contact.segment F T i (socket x) n)) =
    Flow.join (sift Differs ((L₀).item x) ((L₀).family w))
      (Contact.segment F T i (socket ((L₀).item x)) n)
  rw [(L₀).sift_root,(L₀).socket_image,shifted_segment]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
