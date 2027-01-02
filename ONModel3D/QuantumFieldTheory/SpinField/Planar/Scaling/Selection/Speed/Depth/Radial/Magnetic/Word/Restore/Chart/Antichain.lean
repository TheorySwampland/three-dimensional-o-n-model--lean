module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Support

/-! Two distinct windows cannot share a descendant. At one window the equal-level separation of the actual layout is sufficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart

open Finset Filter Critical
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Network.Diagram (radius_triangle radius_distance_comm)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical
open Shield.Cascade
open Shield.Cascade.Placement (mesh shell)
open Shield.Frontier.Letter.Physical
open Shield.Zoom (Cluster)
open Shield.Lattice (Regular point size)
open Experiment (Layout)
attribute [local instance 2000] indexDecidable stopDecidable

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n i₀ : ℕ} {H t : ℝ}
variable [Fintype I] (C : Chart m n H t p d)
variable {L : Layout m} {A : Finset L.Index}
variable {C} (h : C.Present i₀ L)

theorem injective (hH : 100 ≤ H) (hw : Wide p) (ht : 100 ≤ t) :
    Function.Injective (node h) := by
  rintro ⟨i,v⟩ ⟨j,w⟩ he
  have hh := center_band h hH ht ⟨i,v⟩
  rw [he] at hh
  have hij : i = j := same hw ht hh (center_band h hH ht ⟨j,w⟩)
  subst j
  have hv : v.val = w.val := congrArg L.slot he
  rw [Subtype.ext hv]

theorem descendant_band (hH : 100 ≤ H) (ht : 100 ≤ t) (hL : Regular L)
    (v : C.Letter) {x : L.Index} (hx : x ∈ below L (node h v)) :
    coordinate (spacing m n i₀) L x ∈ band p d t v.1 :=
  cell_band h hH ht v (descendant _ hL hx)

theorem apart (hH : 100 ≤ H) (hw : Wide p) (ht : 100 ≤ t)
    (hL : Regular L) (hs : L.Separate) :
    (support h : Set L.Index).Pairwise fun i j => Disjoint (below L i) (below L j) := by
  intro i hi j hj hne
  obtain ⟨v,_,rfl⟩ := mem_image.mp hi
  obtain ⟨w,_,rfl⟩ := mem_image.mp hj
  refine disjoint_left.mpr fun x hv hw' => ?_
  have he := same hw ht (descendant_band h hH ht hL v hv)
    (descendant_band h hH ht hL w hw')
  have hlev : L.level (node h v) = L.level (node h w) :=
    congrArg (fun i => C.level i₀ i + 1) he
  exact disjoint_left.mp (below_apart hs hlev hne) hv hw'

def layout (hH : 100 ≤ H) (hw : Wide p) (ht : 100 ≤ t) :
    Placement.Layout (support h) (spacing m n i₀) (label p d) (sizeAt p d ht)
      (C.level i₀) C.u C.z where
  slot := ⟨fun v => ⟨node h v,member h v⟩,fun _ _ hv =>
    injective h hH hw ht (congrArg Subtype.val hv)⟩
  present i w := h ⟨i,w⟩
  placed _ _ := rfl
  ample i := by rw [C.mesh_eq,size_ratio]; exact C.ample hH i
  round i := by rw [C.mesh_eq,size_ratio]; exact C.round i
  near i := by rw [C.mesh_eq]; exact C.near i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart
end
