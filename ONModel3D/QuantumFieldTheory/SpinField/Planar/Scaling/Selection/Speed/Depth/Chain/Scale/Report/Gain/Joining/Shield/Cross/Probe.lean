module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cross.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Payment

/-! The operational probe divides only by the current slot price. Its scalar is the unpriced addition of that letter on every admissible diagram. -/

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

include hc

theorem probe_at (hχ : a.val ≤ χ.val) (hv : v ≤ u) (hi : i ∈ U)
    (z : Fiber F v r {i}) (f : Table.Map (Fiber F u r U))
    (w : Flow.Family) (hw : Carrier F u r U w) :
    scalar c a (Band.probe a χ (Splice.fixed f) z) w = addLetter F c z.val (scalar c a f) w := by
  have he := Band.probe_read (net_pay hc a (Splice.fixed f)) hχ hv hi z ⟨w,hw⟩
  have ht := scalar_priced hc a (Band.probe a χ (Splice.fixed f) z) (i,⟨w,hw⟩)
  rw [Splice.fixed_apply] at ht
  rw [scalar_at] at he
  exact mul_left_cancel₀ (show Transfer.amount c w ≠ 0 from (pow_pos (one_pos.trans_le hc) _).ne')
    (ht.symm.trans he)

theorem probe_symmetric (hf : Fit F) (hχ : a.val ≤ χ.val) (hv : v ≤ u) (hi : i ∈ U)
    (z : Fiber F v r {i}) (h : Symmetric a (Splice.fixed f)) :
    Symmetric a (Splice.fixed (Band.probe a χ (Splice.fixed f) z)) := by
  refine from_scalar hc hf fun w w' hw hw' he => ?_
  rw [probe_at hc hχ hv hi z f _ hw,probe_at hc hχ hv hi z f _ hw']
  exact natural (z.property.enlarge hv (singleton_subset_iff.mpr hi))
    (scalar_natural hf h c) c _ _ hw hw' he

theorem front_at (hθ : a.val ≤ θ.val) (hw : Carrier F u r U w)
    (hi : i ∈ U) (f : Table.Map (Fiber F u r U)) (t : Fiber F u r {i}) :
    Slot.price F θ.val t.val * Band.front a θ w i (Splice.fixed f) t =
      Transfer.amount c t.val * addLetter F c w (scalar c a f) t.val := by
  rw [Band.front_value (net_pay hc a (Splice.fixed f)) hθ hw hi,scalar_at,mul_left_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Cross
end
