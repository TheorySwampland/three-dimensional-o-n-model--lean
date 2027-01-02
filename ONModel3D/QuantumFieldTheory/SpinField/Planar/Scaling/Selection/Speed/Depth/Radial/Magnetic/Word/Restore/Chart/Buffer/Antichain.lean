module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Occurs

/-! Use pairwise disjoint physical bands for the entire assignment. If two descendants coincide, their common physical point identifies the same position, including its depth index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart.Buffer

open Finset Filter Critical
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Shield.Cascade
open Shield.Frontier.Letter.Physical
open Shield.Zoom (Cluster)
open Shield.Lattice (Regular)
open Experiment (Layout)
open Ancestor (names)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n i₀ : ℕ} {H t : ℝ}

theorem same (hw : (Set.univ : Set (Position d)).PairwiseDisjoint (band p d t))
    {x : Point 2} {i j : Position d} (hi : x ∈ band p d t i) (hj : x ∈ band p d t j) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (hw (Set.mem_univ i) (Set.mem_univ j) hij) hi hj

variable [Fintype I] {C : Chart m n H t p d} {L : Layout m} (h : C.Present i₀ L)

theorem injective (hH : 100 ≤ H)
    (hw : (Set.univ : Set (Position d)).PairwiseDisjoint (band p d t)) (ht : 100 ≤ t) :
    Function.Injective (node h) := by
  rintro ⟨i,v⟩ ⟨j,w⟩ he
  have hv := center_band h hH ht ⟨i,v⟩
  rw [he] at hv
  have hij : i = j := same hw hv (center_band h hH ht ⟨j,w⟩)
  subst j
  have hz : v.val = w.val := congrArg L.slot he
  rw [Subtype.ext hz]

theorem apart (hH : 100 ≤ H)
    (hw : (Set.univ : Set (Position d)).PairwiseDisjoint (band p d t)) (ht : 100 ≤ t)
    (hL : Regular L) (hs : L.Separate) :
    (support h : Set L.Index).Pairwise fun i j => Disjoint (below L i) (below L j) := by
  intro i hi j hj hij
  obtain ⟨v,_,rfl⟩ := mem_image.mp hi
  obtain ⟨w,_,rfl⟩ := mem_image.mp hj
  refine disjoint_left.mpr fun x hx hy => ?_
  have he := same hw (descendant_band h hH ht hL v hx) (descendant_band h hH ht hL w hy)
  have hl : L.level (node h v) = L.level (node h w) :=
    congrArg (fun i => C.level i₀ i + 1) he
  exact disjoint_left.mp (below_apart hs hl hij) hx hy

def layout (hH : 100 ≤ H)
    (hw : (Set.univ : Set (Position d)).PairwiseDisjoint (band p d t)) (ht : 100 ≤ t) :
    Placement.Layout (support h) (spacing m n i₀) (label p d) (sizeAt p d ht)
      (C.level i₀) C.u C.z where
  slot := ⟨fun v => ⟨node h v,member h v⟩,fun _ _ hv =>
    injective h hH hw ht (congrArg Subtype.val hv)⟩
  present i w := h ⟨i,w⟩
  placed _ _ := rfl
  ample i := by rw [C.mesh_eq,size_ratio]; exact C.ample hH i
  round i := by rw [C.mesh_eq,size_ratio]; exact C.round i
  near i := by rw [C.mesh_eq]; exact C.near i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart.Buffer
end
