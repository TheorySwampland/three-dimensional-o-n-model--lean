module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Sites
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Activation.Decision

/-! An unseen label removes exactly one cell of the bulk integration domain. The ordinary branch is left on the complement of all unvisited positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow
open Acceleration.Start.Local (region site)
open scoped Classical
variable {r : ℝ} {V : Finset Site} {l : List ↥V} {i : ↥V}

theorem open_head {S : Set Network.Volume.Space} (hS : region r (named (i::l)) ⊆ S) :
    region r {i.val} ⊆ S := by
  intro y hy
  refine hS (show site r y ∈ named (i::l) from ?_)
  rw [named_cons]
  exact mem_insert.mpr (Or.inl (mem_singleton.mp hy))

theorem open_tail {S : Set Network.Volume.Space} (hS : region r (named (i::l)) ⊆ S)
    (hn : (i::l).Nodup) :
    region r (named l) ⊆ S \ region r {i.val} := by
  intro y hy
  change site r y ∈ named l at hy
  refine ⟨hS (show site r y ∈ named (i::l) from ?_),?_⟩
  · rw [named_cons]
    exact mem_insert_of_mem hy
  intro he
  exact fresh_named hn ((mem_singleton.mp he : site r y = i.val) ▸ hy)

theorem removed_cell (r : ℝ) (i : ↥V) (l : List ↥V) (S : Set Network.Volume.Space) :
    S \ region r (named (i::l)) = (S \ region r {i.val}) \ region r (named l) := by
  ext y
  simp only [named_cons,region,Set.mem_sdiff,Set.mem_preimage,mem_coe,mem_insert,mem_singleton]
  tauto

theorem ordinary_region (r : ℝ) (V : Finset Site) :
    regionSet (Set.univ \ region r V) = (Cell.choose r V).cell ∅ none := by
  ext ⟨w,y⟩
  change (y ∈ Set.univ ∧ site r y ∉ V) ↔ (Cell.choose r V).pick ∅ (w,y) = none
  refine ⟨fun h => Cell.choose_none _ _ h.2,fun h => ⟨Set.mem_univ _,?_⟩⟩
  intro hy
  have he := (Cell.choose_iff (r := r) ∅ w y ⟨_,hy⟩).mpr ⟨rfl,notMem_empty _⟩
  rw [h] at he
  contradiction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
