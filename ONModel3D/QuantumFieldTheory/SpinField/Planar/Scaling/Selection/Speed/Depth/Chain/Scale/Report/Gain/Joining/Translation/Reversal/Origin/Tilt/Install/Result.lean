module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Install.Stored
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Install.Assembled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Install.Point

/-! Restore the selected letters in the original multilinear section of any symmetric chart. Changes of aperture and price occur before moving a single slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Install

open Finset Network Network.Flow Acceleration
open Scaling.Selection.Letter.Period.Magnetic
open Initial (Tested)
open Support (Space Fiber point)
open Start (includeCell)
open Mark.Tree (nodes)
open Precision.Circuit
open Shield.Frontier.Letter.Activation.Route.Trace
open Function (update_self update_of_ne)
open scoped Classical

variable {κ : Type} {G : Frame κ} {u u₀ v r : ℝ} {X V Y : Finset Site}
    {θ χ : Wide} (hr : 0 < r) (h₀ : r/2 ≤ u) (hu : u ≤ u₀)
    (hv : v ≤ r/2) (hA : 1 ≤ G.protect) (hs : r/2 < 1/2)
    (hV : V ⊆ X) (hY : Y ⊆ X) (hd : Disjoint Y V)
    (hg : u + v < r) (hχ : θ.val ≤ χ.val)
    (S : Table.Map (Fiber G u r X)) (T : Table.Map (Fiber G u₀ r X))
    (U : ↥V → Space G v r {0}) (q : ↥Y → Space G (r/2) r {0})
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
open Direct.Stack (Symmetric)

include hV hd hg in
theorem result (hT : Symmetric χ T)
    (he : ∀ z : Fiber G u r X, Slot.price G θ.val z.val * S z =
      Slot.price G χ.val z.val * T (Aperture.wide hu z)) :
    N.eval _ (includeCell G r le_rfl hY
      ((Start.layout G hr h₀ Y.equivFin.symm).product θ hA hs
        (fun i => Start.drop G (r/2) r {0} hχ (q (Y.equivFin.symm i)))))
      (Component.Splice.collect θ χ (fun i => Start.move G v r i.val (U i)) (univ : Finset ↥V).toList S) =
    sectionMap hr (h₀.trans hu) hA hs χ T (fun j =>
      if h : j.val ∈ V then includeCell G r hv (Subset.refl {0}) (U ⟨j.val,h⟩)
      else pad χ Y q j.val) := by
  refine congrFun (Exterior.Separate.agree χ (stored_active hr h₀ hA hs hY hχ S q (V:=V) (v:=v))
    (assembled_active hr h₀ hu hv hA hs hV T q (χ:=χ)) ?_) U
  intro a
  refine congrFun (Exterior.Separate.agree χ
    (stored_passive hr h₀ hA hs hY hχ S (fun i => point χ (a i)))
    (assembled_passive hr h₀ hu hv hA hs hY hd T (fun i => point χ (a i)) (χ:=χ)) ?_) q
  exact fun b => point_eq hr h₀ hu hv hA hs hV hY hd hg hχ S T a b hT he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Install
end
