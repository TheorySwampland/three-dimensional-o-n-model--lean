module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Displace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Reprice

/-! Keep the depth of every lower-end correction and use the physical side law on the old frame for the upper response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Calibration.Symmetry
open Acceleration.Start
open Acceleration.Start.Transfer (Pair Values)
open Acceleration.Start.Transfer.Shell (Root)
open Acceleration.Support (Carrier Fiber)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {X Y : Finset Site} {u r K : ℝ} {a : Wide}
    {R : Rigid} {γ : Group3} {p p' : Root} {w z : Flow.Family}
    {i j : Pair G} {W V P : Values}
set_option maxHeartbeats 950000
open QFTInfra.Foundation (Point radius)
variable (d₀ : Point 2) (hw : Carrier G u r X p.2.2) (hm : IsMark p.2.2 p.2.1)
local notation "R₀" => displacement d₀
open MeasureTheory
open Seam.Tip (Leg location pointer)
variable (h : Room.Ample G T K) (hs : Contact.Setup G T u)
    (hW : InOrder d₀ G u r X W W) (hV : InOrder d₀ G u r X V P)

include hs hV in
theorem shifted_point (hw' : Carrier G u r X w) {m : ℕ} (hp : IsPoint w m)
    (a : Wide) {d : ℕ} (b : Contact.End G) (j : Fin d) (z : Table.Map (Contact.Index d)) :
    Seam.Tip.response T b j z V (a,m,w) =
      Seam.Tip.response T b j z P (a,m,(R₀).family w) := by
  obtain ⟨_,ht⟩ := hs.ample
  rw [Seam.Tip.response,Seam.Tip.response]
  refine tsum_congr fun n => ?_
  have hi : Seam.Tip.sample j ((a,m,(R₀).family w),n) = Seam.Tip.sample j ((a,m,w),n) := by
    simp only [Seam.Tip.sample,Seam.Tip.start,Contact.entry,Flow.root,(R₀).leg_item hp,
      shifted_color]
  have he : Seam.Tip.target T b ((a,m,(R₀).family w),n) =
      (R₀).family (Seam.Tip.target T b ((a,m,w),n)) := by
    simp only [Seam.Tip.target,Seam.Tip.start,Contact.entry,(R₀).leg_item hp]
    exact (shifted_edit d₀ ht.margins b n w _).symm
  rw [hi,he]
  exact congrArg (_ * ·) (hV _ (Seam.Tip.carrier (p := (a,m,w)) hs hw' hp b n))

include hs hw hm hV in
theorem shifted_endpoint (i : Pair G) (l : Leg G i) {d : ℕ}
    (b : Contact.End G) (j : Fin d) (z : Table.Map (Contact.Index d)) :
    Seam.Tip.response T b j z V (location i l p) =
      Seam.Tip.response T b j z P (location i l (translated d₀ p)) := by
  rw [translated_tip d₀ hm]
  exact shifted_point d₀ hs hV (outside hs hw hm i) (Seam.Tip.point i l p) p.1 b j z

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {o : F.Tables} {d : ℕ} {M : Motor F T d o}

include hw hm in
theorem shifted_side (hz : Carrier G u r Y ((R₀).family p.2.2))
    (hf : Fit F) (hA : Intrinsic.Aligned F G)
    (h₁ : Turn.Integral.Seam.Sides M W) (b : Fin F.ends.count) (j : Fin d) :
    (M.side true b).form W (Seam.half F true p,j) =
      (M.side true b).form W (Seam.half F true (translated d₀ p),j) := by
  have H : Match R₀ G u r X Y p (translated d₀ p) := ordered hw hz hm p.1
  obtain ⟨hn,hq⟩ := H.first hA.reverse.ratio
  have ho : Room.Pane F true (Seam.half F true p).1 (Seam.half F true p).2 :=
    Seam.pane (p := p) hf (hA.reverse.carrier hw) hm true
  have hy : Room.Pane F true (Seam.half F true (translated d₀ p)).1
      (Seam.half F true (translated d₀ p)).2 :=
    Seam.pane (p := translated d₀ p) hf (hA.reverse.carrier hz) H.right true
  rw [hq] at hy
  have he : (nodes (F.topWord b Frame.unit.2)).image (Cube.item (R₀).turn) =
      nodes (F.topWord b Frame.unit.2) := by
    rw [show Cube.item (R₀).turn = id from funext Cube.item_one,image_id]
  have ht := h₁.moved R₀ ho hy hn b b j he
  rw [plain_sign,plain_sign,one_mul,one_mul,← hq] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
