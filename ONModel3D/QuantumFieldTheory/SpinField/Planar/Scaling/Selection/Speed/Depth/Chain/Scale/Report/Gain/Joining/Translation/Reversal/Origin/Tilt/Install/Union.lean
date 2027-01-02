module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Install.Nodes

/-! Identification of the entire installed configuration uses equality of the node sets only, independently of the order of the collected slots. -/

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
open Component.Splice (install install_nodes named_all)

variable (a : ↥V → Fiber G v r {0}) (b : ↥Y → Fiber G (r/2) r {0})

include hV hY hd in
theorem combined_nodes :
    nodes (graph hr (h₀.trans hu) (combined hv a b (X := X))).val =
      nodes (graph hr h₀ b).val ∪ univ.biUnion (fun i => nodes (placed a i).val) := by
  rw [graph_nodes,graph_nodes]
  ext z
  simp only [mem_biUnion,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨j,hj⟩
    by_cases h : j.val ∈ V
    · rw [placed_active hv a b j h] at hj
      exact Or.inr ⟨_,hj⟩
    by_cases h' : j.val ∈ Y
    · rw [placed_passive hv a b j h h'] at hj
      exact Or.inl ⟨_,hj⟩
    rw [placed_absent hv a b j h h'] at hj
    exact (notMem_empty _ hj).elim
  rintro (⟨i,hi⟩|⟨i,hi⟩)
  · refine ⟨⟨i.val,hY i.property⟩,?_⟩
    rw [placed_passive hv a b (⟨i.val,hY i.property⟩ : ↥X) (disjoint_left.mp hd i.property) i.property]
    exact hi
  refine ⟨⟨i.val,hV i.property⟩,?_⟩
  rw [placed_active hv a b (⟨i.val,hV i.property⟩ : ↥X) i.property]
  exact hi

def anchor (hr : 0 < r) (h₀ : r/2 ≤ u) (hY : Y ⊆ X) (b : ↥Y → Fiber G (r/2) r {0}) :
    Fiber G u r X :=
  ⟨(graph hr h₀ b).val,(graph hr h₀ b).property.enlarge le_rfl hY⟩

include hV hd hg in
theorem installed_nodes :
    nodes (Aperture.wide hu (install (placed a) (anchor hr h₀ hY b)
      (univ : Finset ↥V).toList)).val =
      nodes (graph hr (h₀.trans hu) (combined hv a b (X := X))).val := by
  rw [combined_nodes hr h₀ hu hv hV hY hd a b]
  change nodes (install (placed a) (anchor hr h₀ hY b) _).val = _
  rw [install_nodes (placed a) hr h₀ hg hV (by rw [named_all]; exact hd) hY
    (graph hr h₀ b).property (Finset.nodup_toList univ),Finset.toList_toFinset]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Install
end
