module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Install
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Nodes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Lowering

/-! Combine the moved columns and the passive columns on the original observation table. Keep the two radii and prices in their actual order. -/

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
def spread (hv : v ≤ r/2) (χ : Wide)
    (U : ↥V → Space G v r {0}) (q : ↥Y → Space G (r/2) r {0}) (j : Site) :=
  if h : j ∈ V then includeCell G r hv (Subset.refl {0}) (U ⟨j,h⟩) else pad χ Y q j

def payload :=
  includeCell G r le_rfl hY
    ((Start.layout G hr h₀ Y.equivFin.symm).product θ hA hs
      (fun i => Start.drop G (r/2) r {0} hχ (q (Y.equivFin.symm i))))

def stored :=
  N.eval _ (payload hr h₀ hA hs hY hχ q)
    (Component.Splice.collect θ χ (fun i => Start.move G v r i.val (U i)) (univ : Finset ↥V).toList S)

def assembled (χ : Wide) :=
  sectionMap hr (h₀.trans hu) hA hs χ T (fun j => spread hv χ U q j.val)

theorem spread_at (i : ↥V) :
    spread hv χ U q i.val = includeCell G r hv (Subset.refl {0}) (U i) := dite_eq_left i.property

include hd in
theorem spread_other (i : ↥Y) : spread hv χ U q i.val = q i := by
  rw [spread,dite_eq_right (disjoint_left.mp hd i.property),pad,dite_eq_left i.property]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Install
end
