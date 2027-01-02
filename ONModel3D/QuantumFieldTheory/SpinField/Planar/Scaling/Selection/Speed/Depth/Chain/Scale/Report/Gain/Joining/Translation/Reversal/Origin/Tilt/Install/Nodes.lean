module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Install.Entry

/-! On point masses the full layout carries exactly the translated nodes in its passive and its selected slots. Empty sites contribute none. -/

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
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable (a : ↥V → Fiber G v r {0}) (b : ↥Y → Fiber G (r/2) r {0})

def graph (hr : 0 < r) (h₀ : r/2 ≤ u) (b : ↥Y → Fiber G (r/2) r {0}) :=
  (Start.layout G hr h₀ Y.equivFin.symm).assemble (fun i => b (Y.equivFin.symm i))

def placed (a : ↥V → Fiber G v r {0}) (i : ↥V) := Start.relocate i.val (a i)

def combined (hv : v ≤ r/2) (a : ↥V → Fiber G v r {0}) (b : ↥Y → Fiber G (r/2) r {0})
    (i : ↥X) : Fiber G (r/2) r {0} :=
  if hi : i.val ∈ V then Aperture.wide hv (a ⟨i.val,hi⟩) else
  if hi : i.val ∈ Y then b ⟨i.val,hi⟩ else Support.unit G (r/2) r {0}

theorem graph_nodes :
    nodes (graph hr h₀ b).val = univ.biUnion (fun i => nodes (placed b i).val) := by
  let L := Start.layout G hr h₀ Y.equivFin.symm
  ext z
  have he (i : Fin Y.card) :
      z ∈ (nodes (b (Y.equivFin.symm i)).val).image (act (L.center i,L.scale i)) ↔
      z ∈ nodes (placed b (Y.equivFin.symm i)).val := by
    let j := Y.equivFin.symm i
    change z ∈ (nodes (b j).val).image (act (r • embed j.val,⟨1,one_pos⟩)) ↔
      z ∈ nodes (Placement.translate (r • embed j.val) (b j).val)
    rw [Exterior.act_one,Turn.translated]
  rw [graph,Turn.assembled,mem_biUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,mem_univ _,(he i).mp hi⟩
  rintro ⟨j,_,hj⟩
  obtain ⟨i,rfl⟩ := Y.equivFin.symm.surjective j
  exact ⟨i,(he i).mpr hj⟩

theorem placed_active (i : ↥X) (hi : i.val ∈ V) :
    (placed (combined hv a b) i).val = (placed a ⟨i.val,hi⟩).val := by
  rw [placed,combined,dite_eq_left hi]
  rfl

theorem placed_passive (i : ↥X) (hi : i.val ∉ V) (hi' : i.val ∈ Y) :
    (placed (combined hv a b) i).val = (placed b ⟨i.val,hi'⟩).val := by
  rw [placed,combined,dite_eq_right hi,dite_eq_left hi']
  rfl

theorem placed_absent (i : ↥X) (hi : i.val ∉ V) (hi' : i.val ∉ Y) :
    nodes (placed (combined hv a b) i).val = ∅ := by
  rw [placed,combined,dite_eq_right hi,dite_eq_right hi']
  change nodes (Placement.translate (r • embed i.val) (Support.unit G (r/2) r {0}).val) = ∅
  rw [Turn.translated,node_unit,image_empty]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Install
end
