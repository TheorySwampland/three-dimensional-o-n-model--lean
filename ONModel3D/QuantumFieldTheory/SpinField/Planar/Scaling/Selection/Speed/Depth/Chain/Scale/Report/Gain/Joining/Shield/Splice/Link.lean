module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Value

/-! After the active graph is evaluated, the actual charge of the passive letter cancels. This uses only legal outputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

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
open Transfer (amount)
open Diamond (Natural Linked)
open Scaling.Selection.Letter.Period.Magnetic (N)
variable {a : Wide} {c : ℝ}
    {P : Table.Map (Site × Fiber F u r X)} {Q : Table.Map (Site × Fiber F u r U)}

theorem Stage.test (H : Stage F u r X U w z p s r' B C)
    (hf : Fit F) (hc : 1 ≤ c) (hQ : Symmetric a Q)
    {f : Table.Map (Fiber F u r X)}
    (hf₀ : ∀ y : Fiber F u r X, Slot.price F a.val y.val * f y =
      Transfer.amount c p * (Transfer.amount c y.val * Cell.attach F p (Component.net c a Q i) y.val)) :
    Test s r' B C a p (fixed f) (held i Q) := by
  refine ⟨fun y => natural (symmetric_held hQ i) y,?_⟩
  intro x y α β hα hβ h
  have h₀ := H.home α hα
  have h₁ := H.frame.remote.disjoint hf hα
  have h₂ := Cell.free_of_union hβ h h₁
  have h₃ := Acceleration.Support.joined (h₀.enlarge le_rfl H.part) H.outer h₂
  have h₄ := retained h₃ hβ (h.trans (nodes_join α p).symm)
  have he : Component.paid a (fixed f) x α =
      Transfer.amount c p * (Transfer.amount c α * Cell.attach F p (Component.net c a Q i) α) := by
    rw [Component.paid,dite_eq_left h₀,fixed_apply]
    exact hf₀ ⟨α,h₀⟩
  have hn : Transfer.amount c (Flow.join α p) ≠ 0 := (pow_pos (one_pos.trans_le hc) _).ne'
  rw [held_price,hQ i _ _ h₄ h₃ (h.trans (nodes_join α p).symm),one_mul,he,
    Cell.attach,ite_eq_left h₂,Component.net,mul_left_comm,← mul_assoc,
    ← Transfer.amount_join,mul_div_cancel₀ _ hn]

theorem Stage.narrow (H : Stage F u r X U w z p s r' B C) (hs : Contact.Setup F T u) :
    Contact.Setup F T s :=
  ⟨hs.ample,hs.fit,hs.templates,H.radius.trans hs.small⟩

theorem Stage.toCarrier (H : Stage F u r X U w z p s r' B C) :
    Carrier F u r X w := H.home _ H.localCarrier

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
