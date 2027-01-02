module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Child.Install
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Child.Cavity

/-! Any bounded real function of the specified child letters has a uniform normalized cost on the same exterior. Deleting a finite collar is paid only once. -/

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
    {T : Tilt (Word A m)} {t δ K B : ℝ} {S Y : Finset Site}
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

include hS hd hg hT he hk hq hx in
theorem cloud (h : T.Disk δ K) (ht : |t| < δ) (hB : 0 ≤ B)
    (f : (↥S → Word A m) → ℝ) (hf : ∀ x, |f x| ≤ B) :
    |(∑ p, f p * installed T t hr h₀ hA hs hY hχ S₀ k q p) / (T.partition t).re| ≤
      B * 2^(T.zone \ Y).card := by
  have hh := installed_read T t hr h₀ hu hv hA hs hS hY hd hg hχ S₀ T₀ k q hT he hk hq hx
  simp_rw [hh]
  exact cavity_bound f h ht hB hf Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child
end
