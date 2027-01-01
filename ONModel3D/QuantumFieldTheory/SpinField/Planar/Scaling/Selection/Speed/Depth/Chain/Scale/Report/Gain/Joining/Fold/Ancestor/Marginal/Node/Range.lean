module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Node.Cell


/-! Every contributing child has an interior parent. All children and all retained local energy centers are present at a parent in the inner half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Node

open Finset Reference
open Recovery.Layer.Band.Tree (combine grid child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Update (Layers)
open scoped Classical

variable {A : Type} {m N n d : ℕ}

open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band.Tree (child_mem index_iff)
open Update.Ring (full)
open Critical.Cut (box_subset)

variable {u : Site} {s : ℕ}

theorem fringe (m N : ℕ) :
    3*combine N m/4 ≤ combine (3*N/4+1) m := by
  have h := Nat.mul_le_mul_right (width m) (by omega : 3*N ≤ 4*(3*N/4+1))
  rw [mul_assoc,mul_assoc] at h
  unfold combine
  omega

theorem inner (m : ℕ) (hs : 8*s ≤ N) (hN : 4 ≤ N) :
    combine (N/2+s) m ≤ 3*combine N m/4 := by
  have h := Nat.mul_le_mul_right (width m) (by omega : 4*(N/2+s)+1 ≤ 3*N)
  rw [add_mul,one_mul,mul_assoc,mul_assoc] at h
  have h' : m ≤ width m := by unfold width;omega
  unfold combine
  omega

theorem active_inside (ha : (active m N u).Nonempty) :
    u ∈ box (3*N/4+1) := by
  obtain ⟨i,hi⟩ := ha
  have hx := box_subset (fringe m N) (mem_active.mp hi)
  rw [← index_iff,Block.mem_tile.mp (child_mem m u i)] at hx
  exact hx

theorem inner_move (m : ℕ) (hu : u ∈ box (N/2)) (hs : 8*s ≤ N) (hN : 4 ≤ N) :
    StatisticalMechanics.move (width m • u) (box (combine s m)) ⊆ full m N :=
  (block_place (move_inside hu le_rfl) m).trans (box_subset (inner m hs hN))

theorem active_all (m : ℕ) (hu : u ∈ box (N/2)) (hN : 4 ≤ N) :
    active m N u = univ := by
  refine eq_univ_of_forall fun i => mem_active.mpr ?_
  have hi := (grid (N/2) m (⟨u,hu⟩,i)).property
  have hc := inner (s := 0) m (by omega) hN
  rw [add_zero] at hc
  exact box_subset hc hi

theorem active_room (ha : (active m N u).Nonempty) (hs : 8*s ≤ N) (hN : 8 ≤ N) :
    StatisticalMechanics.move u (box s) ⊆ box N :=
  move_inside (active_inside ha) (by omega)

theorem outside (hu : u ∉ box (N/2)) (hs : 4*s ≤ N) :
    Disjoint (StatisticalMechanics.move u (box s)) (box (N/4)) := by
  refine Finset.disjoint_left.mpr fun v hv ht => ?_
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
  have h : u+w ∈ box (N/4) := ht
  exact hu (by
    simpa only [add_neg_cancel_right] using add_inside h (neg_inside hw) (by omega : N/4+s ≤ N/2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Node
end
