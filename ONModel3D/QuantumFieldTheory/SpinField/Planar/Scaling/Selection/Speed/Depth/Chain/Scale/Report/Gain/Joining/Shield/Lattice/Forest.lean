module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Range
import Mathlib.Tactic.Linarith

/-! The private tree has no unmatched entries below its mothers.
The integer radius includes every site and private cell at or
inside the scheduled distance. -/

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

open Frontier.Letter.Physical (Closed mother_unique)
open Stress.Fixed.Construction.Mesh.Root.Block (norm_discrete)
open Layer.Sensor (children)

theorem group_of_dist (he : L.level j = L.level i)
    (hd : dist (point L ℓ N i) (point L ℓ N j) < (R+1:ℝ)*size m ℓ N (L.level i)) :
    j ∈ group L i R := by
  rw [same_dist he.symm,dist_comm,mul_comm (R+1:ℝ)] at hd
  refine mem_group.mpr ⟨he,mem_move_box.mpr ?_⟩
  have h := lt_of_mul_lt_mul_left hd (size_pos ..).le
  rw [dist_eq_norm] at h ⊢
  exact norm_discrete h

theorem patch_of_near (h : L.level j = L.level i) (hx : x ∈ L.pixels ℓ j)
    (hd : dist (point L ℓ N i) (loc m ℓ N x) ≤ R*size m ℓ N (L.level i)) :
    x ∈ patch L ℓ i R := by
  refine mem_patch.mpr ⟨j,group_of_dist (ℓ := ℓ) (N := N) h ?_,hx⟩
  have hh := pixel_near (N := N) hx
  rw [dist_comm,h] at hh
  refine (dist_triangle _ (loc m ℓ N x) _).trans_lt ?_
  linarith only [hh,hd,size_pos m ℓ N (L.level i)]

theorem forest_of_patch (hr : Regular L) (hj : L.level j ≤ L.level i)
    (hx : x ∈ L.pixels ℓ j) (hd : x ∈ patch L ℓ i R) : j ∈ forest L i R := by
  obtain ⟨k,hk,hu⟩ := mem_patch.mp hd
  exact mem_forest.mpr ⟨k,hk,below_of_pixel hr hu hx (hj.trans (mem_group.mp hk).1.ge)⟩

theorem forest_pixels (hr : Regular L) (hj : j ∈ forest L i R) :
    L.pixels ℓ j ⊆ patch L ℓ i R := by
  obtain ⟨k,hk,h⟩ := mem_forest.mp hj
  exact fun _ hx => mem_patch.mpr ⟨k,hk,below_pixels hr h ℓ hx⟩

theorem forest_closed (L : Layout m) (i : L.Index) (R : ℕ) : Closed (forest L i R) := by
  intro z hz d
  obtain ⟨k,hk,h⟩ := mem_forest.mp hz
  exact mem_forest.mpr ⟨k,hk,h.trans (Below.daughter z d)⟩

theorem forest_contains (L : Layout m) (i : L.Index) (R : ℕ) : group L i R ⊆ forest L i R :=
  fun j hj => mem_forest.mpr ⟨j,hj,.self _ _⟩

theorem forest_entry (hl : L.Separate) (hj : j ∉ forest L i R)
    {u : L.Index} (hu : u ∈ children L j) (he : u ∈ forest L i R) : u ∈ group L i R := by
  rcases j with p|z
  · exact (notMem_empty _ hu).elim
  obtain ⟨d,_,hd⟩ := mem_image.mp hu
  obtain ⟨k,hk,h⟩ := mem_forest.mp he
  have hai := h.descends
  clear h hu
  cases hai with
  | first => exact hk
  | @step y e h =>
    obtain rfl := mother_unique hl hd
    exact (hj (mem_forest.mpr ⟨_,hk,mem_below.mp (mem_filter.mpr ⟨mem_univ _,h⟩)⟩)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
