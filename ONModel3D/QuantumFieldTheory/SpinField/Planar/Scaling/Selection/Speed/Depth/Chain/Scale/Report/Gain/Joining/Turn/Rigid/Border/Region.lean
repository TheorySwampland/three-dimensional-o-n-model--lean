module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Reading

/-! The opposite volume tests all tips of the lower template, in any enumeration. A rigid image preserves every exclusion and its radial boundary. -/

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
open Motor (tip)
open Seam.Opposite (domain density)

theorem Match.domain (H : Match R G u r X Y p p') (hf : Fit G) (T : Tuning κ)
    (he : transformed R.turn (pairNodes G i) = pairNodes G j) (y : Point 2) :
    (p,y) ∈ Seam.Opposite.domain G T i ↔ (p',R.point y) ∈ Seam.Opposite.domain G T j := by
  obtain ⟨e,hh⟩ := H.positions hf he
  let B := fun (z : Point 2) (a : Item) => G.pit T (a.center,a.scaleOf) ≤ QFTInfra.Foundation.radius (z-a.center)
  have h₁ (a : Item) : B (R.point y) (R.item a) ↔ B y a := by
    simp only [B,R.center,R.scale_of,R.gap,Frame.pit,resize]
  have h₂ : (∀ a, B y (tip G false i.2 a (Seam.half G false p))) ↔
      (∀ a, B (R.point y) (tip G false j.2 a (Seam.half G false p'))) := by
    constructor
    · intro hy a
      obtain ⟨b,rfl⟩ := e.surjective a
      rw [← hh b,h₁]
      exact hy b
    intro hy a
    rw [← h₁,hh]
    exact hy _
  change ((QFTInfra.Foundation.radius (y-(Seam.sphere G p).1) < (Seam.sphere G p).2.val) ∧ _) ↔
    ((QFTInfra.Foundation.radius (R.point y-(Seam.sphere G p').1) < (Seam.sphere G p').2.val) ∧ _)
  refine and_congr ?_ h₂
  rw [H.sphere]
  simp only [Rigid.sphere,R.gap]

theorem Match.weight (H : Match R G u r X Y p p') (hf : Fit G) (T : Tuning κ)
    (he : transformed R.turn (pairNodes G i) = pairNodes G j) (y : Point 2) :
    density G T i (p,y) = density G T j (p',R.point y) := by
  simp only [density,Set.indicator,H.domain hf T he y,H.sphere]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
