module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Opening.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Pointer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Domain

/-! The upper cap and all template locations are unchanged. The lower cap carries the exterior unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Opening

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (slot_eq markSet mem_markSet pair_mark)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open QFTInfra.Foundation (Point)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {u r K : ℝ}
    {X U : Finset Site} {w z v : Flow.Family} {n k m l : ℕ} {i j : Item}
open Transfer.Shell (Root)
open Occurrence (number position index)
open Room (Cut cut_at)
variable {a : Wide} {p p' : Root} {s : Flow.Sphere} {b : Transfer.Pair F}

namespace Common

variable (H : Common F u r X U v p p')
include H

theorem same_half {G : Frame κ} (hr : G.ratio = F.ratio) :
    nodes (Seam.half G true p').1 = nodes (Seam.half G true p).1 ∧
      (Seam.half G true p').2 = (Seam.half G true p).2 := by
  simp only [Seam.half,Motor.half,Seam.index,Motor.seam,hr,Bool.cond_true]
  exact ⟨H.inner,H.shared⟩

theorem upper (b : Transfer.Pair F) : nodes (Seam.inner F b p') = nodes (Seam.inner F b p) := by
  have hh := H.same_half (G := F) rfl
  rw [Seam.inner,Seam.inner,Motor.capped,Motor.capped,nodes_join,nodes_join,hh.1,hh.2]

theorem lower (b : Transfer.Pair F) :
    nodes (Seam.outer F b p') = nodes (Seam.outer F b p) ∪ nodes v := by
  have h₁ : nodes (Seam.half F false p').1 = nodes (Seam.half F false p).1 ∪ nodes v := H.outer
  have h₂ : (Seam.half F false p').2 = (Seam.half F false p).2 := H.shared
  rw [Seam.outer,Seam.outer,Motor.capped,Motor.capped,nodes_join,nodes_join,h₁,h₂,
    union_right_comm]

theorem leg (b : Transfer.Pair F) (i : Seam.Tip.Leg F b) :
    Contact.leg (Seam.outer F b p') (Seam.Tip.pointer b i p') =
    Contact.leg (Seam.outer F b p) (Seam.Tip.pointer b i p) := by
  have hh : (Seam.half F false p').2 = (Seam.half F false p).2 := H.shared
  rw [Seam.Tip.tip,Seam.Tip.tip,Motor.tip,Motor.tip,hh]

theorem domain (T : Tuning κ) (b : Transfer.Pair F) (x : Point 2) :
    (p',x) ∈ Seam.Opposite.domain F T b ↔ (p,x) ∈ Seam.Opposite.domain F T b := by
  have hh : (Seam.half F false p').2 = (Seam.half F false p).2 := H.shared
  simp only [Seam.Opposite.domain,Motor.opposite,Set.mem_ofPred_eq,Motor.tip,hh]

theorem scalar (hp : Slot.Placement F (1/3)) (b : Transfer.Pair F)
    {W : Values} (hW : Diamond.Natural F u r U W) :
    W (Seam.inner F b p') = W (Seam.inner F b p) := by
  have h₁ := (Seam.support (p := p') H.fit H.full H.new hp b).1
  have h₂ := (Seam.support (p := p) H.fit H.small H.old hp b).1
  have hi := (Seam.registration (p := p') H.fit H.full H.new).1
  have hj := (Seam.registration (p := p) H.fit H.small H.old).1
  exact hW _ _ (h₁.enlarge le_rfl (singleton_subset_iff.mpr hi))
    (h₂.enlarge le_rfl (singleton_subset_iff.mpr (H.part hj))) (H.upper b)

end Common

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Opening
end
