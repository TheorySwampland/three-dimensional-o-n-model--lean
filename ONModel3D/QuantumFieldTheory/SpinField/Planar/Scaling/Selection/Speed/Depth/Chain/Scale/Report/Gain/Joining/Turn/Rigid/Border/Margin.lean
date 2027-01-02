module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Reading

/-! Translating a recorded seam translates every excluded template ball. The indicator and the common volume weight therefore move together. -/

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

include hm in
theorem translated_label (i : Pair G) (l : Seam.Tip.Leg G i) :
    Motor.tip G false i.2 l (Seam.half G false (translated d₀ p)) =
      (R₀).item (Motor.tip G false i.2 l (Seam.half G false p)) := by
  rw [← Seam.Tip.tip i l (translated d₀ p),← Seam.Tip.tip i l p,
    translated_outer d₀ hm]
  have hp : Seam.Tip.pointer i l (translated d₀ p) = Seam.Tip.pointer i l p := by
    rw [Seam.Tip.pointer,Seam.Tip.pointer,translated_last d₀ hm]
    rfl
  rw [hp,(R₀).leg_item (Seam.Tip.point i l p)]

include hm in
theorem translated_domain (T : Tuning κ) (i : Pair G) (y : Point 2) :
    (translated d₀ p,(R₀).point y) ∈ Seam.Opposite.domain G T i ↔
      (p,y) ∈ Seam.Opposite.domain G T i := by
  have hh : (Seam.half G false (translated d₀ p)).2 = (R₀).sphere (Seam.half G false p).2 :=
    translated_sphere d₀ hm
  simp only [Seam.Opposite.domain,Motor.opposite,Set.mem_ofPred_eq,Bool.false_eq_true,
    ite_false,translated_label d₀ hm i,hh,Rigid.sphere,(R₀).center,(R₀).scale_of,(R₀).gap,
    Frame.pit,resize]

include hm in
theorem translated_density (T : Tuning κ) (i : Pair G) (y : Point 2) :
    Seam.Opposite.density G T i (translated d₀ p,(R₀).point y) =
      Seam.Opposite.density G T i (p,y) := by
  simp only [Seam.Opposite.density,Set.indicator,translated_domain d₀ hm,
    translated_sphere d₀ hm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
