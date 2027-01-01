module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster.Parent

/-! Pay the added collar only once for each new required letter. Merging and projecting old cells never increase the running cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster

open Critical StatisticalMechanics Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width mem_move_box)
open scoped Classical

variable {s t : Finset Cell} {h : ℕ} {W : Finset Site} {a b : Cell} {x : Site}

variable {m : ℕ}

def singleton (h : ℕ) (x : Site) : Cell := ⟨x,h⟩

def add (m h : ℕ) (s : Finset Cell) (W : Finset Site) :=
  s.image (Cell.parent m) ∪ W.image (singleton h)

theorem cover_add (hm : 1 ≤ m) (hs : thick h s) (W : Finset Site) :
    (rings h s).image (Block.index 0 m) ∪ W ⊆ cover (add m h s W) := by
  intro i hi
  rcases mem_union.mp hi with hr|hw
  · obtain ⟨a,ha,hi⟩ := mem_biUnion.mp (parent_cover hm hs hr)
    exact mem_biUnion.mpr ⟨a,mem_union_left _ ha,hi⟩
  exact mem_biUnion.mpr ⟨singleton h i,mem_union_right _ (mem_image_of_mem _ hw),
    (mem_move_box ..).mpr (by simp [singleton])⟩

theorem thick_add (hs : thick h s) (m : ℕ) (W : Finset Site) : thick h (add m h s W) := by
  intro a ha
  rcases mem_union.mp ha with hx|hx
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact hs b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hx
  exact le_rfl

theorem cost_add (m h : ℕ) (s : Finset Cell) (W : Finset Site) :
    cost h (add m h s W) ≤ cost h s + W.card*(h+h) := by
  have hi : cost h (W.image (singleton h)) ≤ ∑ _ ∈ W, (h+h) :=
    sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  rw [sum_const,smul_eq_mul] at hi
  have he := sum_union_inter (s₁ := s.image (Cell.parent m)) (s₂ := W.image (singleton h))
    (f := fun a => a.cost h)
  exact (Nat.le_add_right _ _).trans (he.le.trans (Nat.add_le_add (parent_cost m h s) hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cluster
end
