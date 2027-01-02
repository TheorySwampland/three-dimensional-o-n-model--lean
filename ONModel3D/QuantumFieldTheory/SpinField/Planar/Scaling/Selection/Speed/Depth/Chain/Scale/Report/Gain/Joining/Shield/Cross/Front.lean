module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cross.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Payment

/-! A fixed, untouched letter commutes through each of the two tests that occur in a first activation. -/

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
variable (hf : Fit F) (hχ : a.val ≤ χ.val) (hv : v ≤ u) (hi : i ∈ U) (hj : j₀ ∈ U)
    (Y : Fiber F v r {j₀}) (h : Symmetric a (Splice.fixed f))

include hc hf hχ hv hi hj h

theorem front_exchange (hθ : a.val ≤ θ.val)
    (hw : Carrier F u r U w) (hp : FreePair F.protect F.ratio.val w Y.val) :
    Band.front a θ (Flow.join w Y.val) i (Splice.fixed f) =
      Band.front a θ w i (Splice.fixed (Band.probe a χ (Splice.fixed f) Y)) := by
  have hy := Y.property.enlarge hv (singleton_subset_iff.mpr hj)
  refine Table.ext fun t => mul_left_cancel₀ (Slot.price_pos F θ.val t.val).ne' ?_
  rw [front_at hc hθ (joined hw hy hp) hi,front_at hc hθ hw hi]
  exact congrArg (_ * ·) (placed (t.property.enlarge le_rfl (singleton_subset_iff.mpr hi))
    hw hy hp (scalar_natural hf h c) (probe_at hc hχ hv hj Y f)).symm

theorem boundary_test (z : Fiber F v r {i})
    (hp : FreePair F.protect F.ratio.val z.val Y.val) :
    Splice.HasPrice a c Y.val
      (Splice.fixed (Band.probe a χ (Splice.fixed (Band.probe a χ (Splice.fixed f) Y)) z))
      (Component.net c a (Splice.fixed (Band.probe a χ (Splice.fixed f) z))) := by
  intro t
  rw [scalar_priced hc,probe_at hc hχ hv hi z _ _ t.2.property,
    scalar_at,mul_left_comm (Transfer.amount c Y.val)]
  exact congrArg (_ * ·) (commute t.2.property
    (z.property.enlarge hv (singleton_subset_iff.mpr hi))
    (Y.property.enlarge hv (singleton_subset_iff.mpr hj)) hp
    (scalar_natural hf h c) (probe_at hc hχ hv hj Y f) (probe_at hc hχ hv hi z f))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Cross
end
