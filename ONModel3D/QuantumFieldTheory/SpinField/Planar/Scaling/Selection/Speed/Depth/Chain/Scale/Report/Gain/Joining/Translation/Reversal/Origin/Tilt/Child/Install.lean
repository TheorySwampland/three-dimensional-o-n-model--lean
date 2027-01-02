module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Child.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Install.Result

/-! Read the prescribed child letters without their tilt factors and leave the remaining charged sites in the original table. The prescribed block can be inserted at the smaller aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child

open Finset Network Network.Flow Acceleration
open Recovery.Letter (Word)
open Translation (Tilt)
open Support (Space Fiber)
open Shield.Frontier.Letter.Activation.Route.Trace
open Direct.Stack (Symmetric)
open Precision.Chart (exposed)
open scoped Classical

variable {κ A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {G : Frame κ} {r u u₀ v : ℝ} {θ χ : Wide} {m : ℕ}
    (T : Tilt (Word A m)) (t : ℝ) {S Y : Finset Site}
    (hr : 0 < r) (h₀ : r/2 ≤ u) (hu : u ≤ u₀)
    (hv : v ≤ r/2) (hA : 1 ≤ G.protect) (hs : r/2 < 1/2)
    (hS : S ⊆ T.zone) (hY : Y ⊆ T.zone) (hd : Disjoint Y S)
    (hg : u + v < r) (hχ : θ.val ≤ χ.val)
    (S₀ : Table.Map (Fiber G u r T.zone)) (T₀ : Table.Map (Fiber G u₀ r T.zone))
    (k : Word A m → Space G v r {0}) (q : Word A m → Space G (r/2) r {0})
    (hT : Symmetric χ T₀)
    (he : ∀ z : Fiber G u r T.zone, Slot.price G θ.val z.val * S₀ z =
      Slot.price G χ.val z.val * T₀ (Aperture.wide hu z))
    (hk : ∀ w, Start.includeCell G r hv (Subset.refl {0}) (k w) = q w)
    (hq : ∑ w, q w = Mask.blank G χ r)
    (hx : ∀ x : ↥T.zone → Word A m, Mask.sectionMap hr (h₀.trans hu) hA hs χ T₀
      (fun i => q (x i)) = exposed T t T.zone x)

def installed (p : ↥S → Word A m) :=
  Mask.Install.stored hr h₀ hA hs hY hχ S₀ (fun i => k (p i)) (outside T t q)

include hS hd hg hT he hk hq hx in
omit [MeasurableSingletonClass A] in
set_option maxHeartbeats 1350000 in
theorem installed_read (p : ↥S → Word A m) :
    installed T t hr h₀ hA hs hY hχ S₀ k q p = marked T t p Y := by
  refine (Mask.Install.result hr h₀ hu hv hA hs hS hY hd hg hχ S₀ T₀
    (fun i => k (p i)) (outside T t q) hT he).trans ?_
  refine Eq.trans ?_ (marked_read T t p _ (fun _ => q) hS hx Y)
  refine congrArg (Mask.sectionMap hr (h₀.trans hu) hA hs χ T₀) (funext fun i => ?_)
  rw [aligned T t q p χ hd hq i]
  split
  · exact hk _
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child
end
