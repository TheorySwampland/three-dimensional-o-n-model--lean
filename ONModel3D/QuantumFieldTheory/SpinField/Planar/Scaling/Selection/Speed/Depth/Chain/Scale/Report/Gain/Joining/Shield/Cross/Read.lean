module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cross.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Test

/-! A test constant in the site label has a single unpriced value on each legal diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Cross

open MeasureTheory Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Local (site)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {u r v b K s r' : ℝ} {X U B C : Finset Site} {i : Site} {j : Item}
    {w z p : Flow.Family}
open Diamond (Natural)
open Transfer (Values)
open Acceleration.Support (joined)
variable {A D c : ℝ} {V : Values} {y : Flow.Family}
open Precision.Seed (Bare)
variable {a η θ χ : Wide} {f : Table.Map (Fiber F u r U)}
    {v₀ : Fiber F v r {i}} {j₀ : Site}
    (hc : 1 ≤ c)

def scalar (c : ℝ) (a : Wide) (f : Table.Map (Fiber F u r U)) :=
  Component.net c a (Splice.fixed f) (0:Site)

theorem scalar_at (x : Site) (f : Table.Map (Fiber F u r U)) (c : ℝ) (a : Wide) :
    Component.net c a (Splice.fixed f) x = scalar c a f := by
  funext w
  rw [scalar,Component.net,Component.net,Component.paid,Component.paid]
  split
  · rw [Splice.fixed_apply,Splice.fixed_apply]
  rfl

include hc in
theorem scalar_priced (a : Wide) (f : Table.Map (Fiber F u r U)) (t : Site × Fiber F u r U) :
    Slot.price F a.val t.2.val * Splice.fixed f t = Transfer.amount c t.2.val * scalar c a f t.2.val := by
  rw [net_pay hc,scalar_at]

theorem scalar_natural (hf : Fit F) (h : Symmetric a (Splice.fixed f)) (c : ℝ) :
    Natural F u r U (scalar c a f) := h.net hf c _

include hc in
theorem from_scalar (hf : Fit F) (h : Natural F u r U (scalar c a f)) :
    Symmetric a (Splice.fixed f) := by
  intro x w z hw hz he
  have h₁ := scalar_priced hc a f (x,⟨w,hw⟩)
  have h₂ := scalar_priced hc a f (x,⟨z,hz⟩)
  rw [pay] at h₁ h₂
  exact h₁.trans ((congrArg₂ (· * ·) (amount_eq hf hw.1 hz.1 he c) (h _ _ hw hz he)).trans h₂.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Cross
end
