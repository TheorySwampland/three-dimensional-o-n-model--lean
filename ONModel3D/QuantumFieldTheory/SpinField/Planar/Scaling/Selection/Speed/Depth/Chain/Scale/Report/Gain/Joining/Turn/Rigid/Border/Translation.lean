module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Preserve

/-! In an ordered translation the actual halves, both templates and the pointer into the lower template keep the original enumeration. -/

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

def translated (p : Root) : Root := (p.1,p.2.1,(R₀).family p.2.2)

theorem plain_sign (w : Flow.Family) : polarity (R₀).turn.2 w = 1 := by
  rw [polarity]
  exact prod_eq_one fun i _ => by split <;> rfl

include hm in
theorem translated_sphere :
    Seam.sphere G (translated d₀ p) = (R₀).sphere (Seam.sphere G p) :=
  (R₀).at_sphere G.ratio hm

include hm in
theorem translated_first :
    (Seam.half G true (translated d₀ p)).1 = (R₀).family (Seam.half G true p).1 := by
  change innerPart G.ratio.val (Seam.sphere G (translated d₀ p)) ((R₀).family p.2.2) = _
  rw [translated_sphere d₀ hm,(R₀).inner]
  rfl

include hm in
theorem translated_last :
    (Seam.half G false (translated d₀ p)).1 = (R₀).family (Seam.half G false p).1 := by
  change outerPart G.ratio.val G.ratio.property (Seam.sphere G (translated d₀ p))
    ((R₀).family p.2.2) = _
  rw [translated_sphere d₀ hm,(R₀).outer]
  rfl

include hm in
theorem translated_inner (i : Pair G) :
    Seam.inner G i (translated d₀ p) = (R₀).family (Seam.inner G i p) := by
  have h : (Seam.half G true (translated d₀ p)).2 = (R₀).sphere (Seam.half G true p).2 :=
    translated_sphere d₀ hm
  rw [Seam.inner,Seam.inner,Motor.capped,Motor.capped,(R₀).join,shifted_pattern,
    translated_first d₀ hm,h]

include hm in
theorem translated_outer (i : Pair G) :
    Seam.outer G i (translated d₀ p) = (R₀).family (Seam.outer G i p) := by
  have h : (Seam.half G false (translated d₀ p)).2 = (R₀).sphere (Seam.half G false p).2 :=
    translated_sphere d₀ hm
  rw [Seam.outer,Seam.outer,Motor.capped,Motor.capped,(R₀).join,shifted_pattern,
    translated_last d₀ hm,h]

include hm in
theorem translated_tip (i : Pair G) (l : Seam.Tip.Leg G i) :
    Seam.Tip.location i l (translated d₀ p) = translated d₀ (Seam.Tip.location i l p) := by
  rw [Seam.Tip.location,Seam.Tip.location,Seam.Tip.pointer,Seam.Tip.pointer,
    translated_last d₀ hm,translated_outer d₀ hm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
