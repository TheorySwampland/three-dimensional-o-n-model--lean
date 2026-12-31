module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Cone

/-! Changing a disjoint branch never changes the records assigned to the
given site. The assertion also handles sites outside the represented box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter
open Joining.Shield.Frontier.Letter.Physical (daughter Closed)
open Joining.Shield.Layer (Target Mask Below)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile index_mem)
open Recovery.Layer.Band.Tree (child child_mem extent combine grid child_child offset index_iff)
open scoped Classical

variable {m i k n N : ℕ} {L R : Layout m} {z : Site}

open Recovery.Letter (Word)

namespace Layout.Area

variable {B U : Type} {x y : L.State B U} (h : L.Area n N)

def Assigned (z : Site) (j : L.Index) :=
  (∀ hz : z ∈ box N, Below L (.inr ⟨(n,z),h.root hz⟩) j) ∧
  ∀ w, ∀ hw : w ∈ box N, Below L (.inr ⟨(n,w),h.root hw⟩) j → z = w

def Equal (z : Site) (x y : L.State B U) := ∀ j, h.Assigned z j → x j = y j

theorem atom [Nonempty U] (he : h.Equal z x y) : L.atom n x z = L.atom n y z := by
  by_cases hz : (n,z) ∈ L.nodes
  · rw [L.atom_eq x hz,L.atom_eq y hz]
    refine he _ ⟨fun _ => Below.self _ _,?_⟩
    intro w hw hb
    simpa only [level,slot,Nat.sub_self,Function.iterate_zero_apply] using h.owner hw hb
  simp only [Layout.atom,dite_eq_right hz]

variable {h}

theorem sub [Nonempty U] {h : L.Area (i+k+1) N}
    (he : h.Equal z x y) (d : ↥(box (extent m k))) :
    L.atom i x (child (extent m k) z d) = L.atom i y (child (extent m k) z d) := by
  by_cases hz : (i,child (extent m k) z d) ∈ L.nodes
  · rw [L.atom_eq x hz,L.atom_eq y hz]
    refine he _ ⟨fun hw => (h.descendants hw d).choose_spec,?_⟩
    exact fun _ hw hb => h.ancestor hw hb
  simp only [Layout.atom,dite_eq_right hz]

theorem input [Nonempty B] {h : L.Area 0 N}
    (he : h.Equal z x y) : L.input x z = L.input y z := by
  by_cases hz : z ∈ L.leaf
  · rw [L.input_eq x hz,L.input_eq y hz]
    funext d
    refine he (.inl (⟨z,hz⟩,d)) ⟨?_,?_⟩
    · intro hw
      exact Below.daughter (L := L) ⟨(0,z),h.root hw⟩ d
    intro w hw hb
    have hv := h.owner hw hb
    change index 0 m (child m z d) = w at hv
    exact (mem_tile.mp (child_mem m z d)).symm.trans hv
  simp only [Layout.input,dite_eq_right hz]

end Layout.Area

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
