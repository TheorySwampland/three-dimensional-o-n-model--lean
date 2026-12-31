module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Territory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The raw box is a union of complete mother tiles. Its attached
private rows are all the descendants of those mothers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Frontier.Letter.Physical (below)
open Stress.Fixed.Construction.Mesh.Root.Block (ball mem_ball)

def group (L : Layout m) (i : L.Index) (R : ℕ) :=
  univ.filter fun j => L.level j = L.level i ∧ L.slot j ∈ StatisticalMechanics.move (L.slot i) (box R)

def forest (L : Layout m) (i : L.Index) (R : ℕ) :=
  (group L i R).biUnion (below L)

def patch (L : Layout m) (ℓ : ℕ) (i : L.Index) (R : ℕ) :=
  (group L i R).biUnion (L.pixels ℓ)

theorem mem_group : j ∈ group L i R ↔
    L.level j = L.level i ∧ L.slot j ∈ StatisticalMechanics.move (L.slot i) (box R) := by simp [group]

theorem group_self (L : Layout m) (i : L.Index) (R : ℕ) : i ∈ group L i R :=
  mem_group.mpr ⟨rfl,mem_move_box.mpr (by rw [dist_self]; positivity)⟩

theorem mem_forest : j ∈ forest L i R ↔ ∃ k ∈ group L i R, Below L k j := by
  simp only [forest,mem_biUnion,mem_below]

theorem forest_level (hj : j ∈ forest L i R) : L.level j ≤ L.level i := by
  obtain ⟨k,hk,h⟩ := mem_forest.mp hj
  have hu : Descends L k j := (mem_filter.mp (mem_below.mpr h)).2
  exact hu.bound.trans (mem_group.mp hk).1.le

theorem mem_patch : x ∈ patch L ℓ i R ↔ ∃ k ∈ group L i R, x ∈ L.pixels ℓ k :=
  mem_biUnion

theorem tick_le_size (m ℓ N a : ℕ) : tick m ℓ N ≤ size m ℓ N a :=
  le_mul_of_one_le_right (tick_pos ..).le (Nat.one_le_cast.mpr (stride_pos ..))

theorem neighbor_near {A : Finset Site} (hx : x ∈ neighborhood A) :
    ∃ y ∈ A, dist (loc m ℓ N y) (loc m ℓ N x) ≤ tick m ℓ N := by
  obtain ⟨y,hy,h⟩ := Recovery.Block.Compact.Cut.near hx
  refine ⟨y,hy,?_⟩
  rw [dist_comm,loc,axis_dist (tick_pos ..)]
  exact mul_le_of_le_one_right (tick_pos ..).le h

theorem group_dist (hj : j ∈ group L i R) :
    dist (point L ℓ N i) (point L ℓ N j) ≤ R*size m ℓ N (L.level i) := by
  obtain ⟨he,hu⟩ := mem_group.mp hj
  rw [same_dist he.symm,dist_comm,mul_comm (R:ℝ)]
  exact mul_le_mul_of_nonneg_left (mem_move_box.mp hu) (size_pos ..).le

theorem forest_dist (h : Regular L) (hj : j ∈ forest L i R) :
    dist (point L ℓ N i) (point L ℓ N j) < (R+1:ℝ)*size m ℓ N (L.level i) := by
  obtain ⟨k,hk,hu⟩ := mem_forest.mp hj
  have hh := below_near (ℓ := ℓ) (N := N) h hu
  rw [(mem_group.mp hk).1] at hh
  refine (dist_triangle _ (point L ℓ N k) _).trans_lt ?_
  linarith only [hh,group_dist (ℓ := ℓ) (N := N) hk,size_pos m ℓ N (L.level i)]

theorem patch_dist (hx : x ∈ patch L ℓ i R) :
    dist (point L ℓ N i) (loc m ℓ N x) < (R+1:ℝ)*size m ℓ N (L.level i) := by
  obtain ⟨k,hk,hu⟩ := mem_patch.mp hx
  have hh := pixel_near (N := N) hu
  rw [(mem_group.mp hk).1] at hh
  refine (dist_triangle _ (point L ℓ N k) _).trans_lt ?_
  linarith only [hh,group_dist (ℓ := ℓ) (N := N) hk,size_pos m ℓ N (L.level i)]

theorem collar_dist (hx : x ∈ neighborhood (patch L ℓ i R)) :
    dist (point L ℓ N i) (loc m ℓ N x) < (R+2:ℝ)*size m ℓ N (L.level i) := by
  obtain ⟨y,hy,hu⟩ := neighbor_near (m := m) (ℓ := ℓ) (N := N) hx
  refine (dist_triangle _ (loc m ℓ N y) _).trans_lt ?_
  linarith only [hu,patch_dist (N := N) hy,tick_le_size m ℓ N (L.level i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
