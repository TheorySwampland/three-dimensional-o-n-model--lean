module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Geometry
import ONModel3D.StatisticalMechanics.Cylinder

/-! The finite perturbation uses all children of the coarse box,
including the sites omitted by the letter channel. Conditioning
outside i fixes its difference from the part that can meet i. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open Reference Reading Reading.Orbit MeasureTheory Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)

open StatisticalMechanics LocalTest
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)

theorem atom_regular (r : ℕ) (u : Site) (f : Hilbert q) : atom hk r u f ∈ regular hk := by
  obtain ⟨N,hN⟩ := (eventually_subset_box (move u (box r))).exists
  exact supported_regular hk (atom_local hk r u f hN)

def contribution (V : Finset Site) (r : ℕ) (h : regular hk) : Hilbert q :=
  ∑ u ∈ V, atom hk r u h.val

theorem contribution_regular (V : Finset Site) (r : ℕ) (h : regular hk) :
    contribution hk V r h ∈ regular hk :=
  (regular hk).sum_mem (fun u _ => atom_regular hk r u h.val)

def potential (n : ℕ) (h : regular hk) : regular hk :=
  ⟨∑ r ∈ range (n+1), contribution hk (box (combine n m)) r h,
    (regular hk).sum_mem (fun r _ => contribution_regular hk _ r h)⟩

def split (n : ℕ) (i : Site) (h : regular hk) : regular hk :=
  ⟨∑ r ∈ range (n+1), contribution hk (box (combine n m) ∩ move i (box r)) r h,
    (regular hk).sum_mem (fun r _ => contribution_regular hk _ r h)⟩

theorem contribution_zero (V : Finset Site) (r : ℕ) : contribution hk V r 0 = 0 := by
  simp only [contribution,Submodule.coe_zero,atom_zero,sum_const_zero]

theorem potential_zero (n : ℕ) : potential hk n 0 = 0 := by
  apply Subtype.ext
  simp only [potential,contribution_zero,sum_const_zero,Submodule.coe_zero]

theorem split_zero (n : ℕ) (i : Site) : split hk n i 0 = 0 := by
  apply Subtype.ext
  simp only [split,contribution_zero,sum_const_zero,Submodule.coe_zero]

theorem separate (V : Finset Site) (i : Site) (r : ℕ) (h : regular hk) :
    condition q i (contribution hk V r h - contribution hk (V ∩ move i (box r)) r h) =
      contribution hk V r h - contribution hk (V ∩ move i (box r)) r h := by
  unfold contribution
  rw [← sum_inter_add_sum_sdiff V (move i (box r)),add_sub_cancel_left,map_sum]
  refine sum_congr rfl fun u hu => atom_fixed hk r u h.val ?_
  rw [mem_move_box,norm_sub_rev,← mem_move_box]
  exact (mem_sdiff.mp hu).2

theorem outside (n : ℕ) (i : Site) (h : regular hk) :
    condition q i (potential hk n h - split hk n i h).val =
      (potential hk n h - split hk n i h).val := by
  simp only [potential,split,Submodule.coe_sub,← sum_sub_distrib,map_sum]
  exact sum_congr rfl fun r _ => separate hk _ i r h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
