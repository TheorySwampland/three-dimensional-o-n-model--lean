module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Register

/-! Realize every registration by an actual point. A stop and a new
site may occupy the same cell without losing either history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Frontier.Letter (Placement Register Mesh Cubes)
open Frontier.Letter.Physical (daughter indexDecidable stopDecidable mem_below)
open Shield.Lattice (Regular size size_pos size_later point point_eq position_mem pixel_near
  center_mem centerAt_eq loc axis_dist)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile width)
open Recovery.Layer.Band.Tree (tile_combine child combine)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m j k ℓ N l r : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}
    {x : L.Index} {z : Site} {E : Finset (ℕ × Site)}

variable (A : Finset L.Index) (E : Finset (ℕ × Site))


def birth : (↥A ⊕ ↥E) → ℕ
  | .inl i => L.level i.val - 1
  | .inr i => i.val.1

def anchor (ℓ : ℕ) : (↥A ⊕ ↥E) → Site
  | .inl i => L.position ℓ i.val
  | .inr i => Stress.Fixed.Construction.Mesh.Root.Block.center 0
      (Experiment.Layout.radius m ℓ (i.val.1+1)) i.val.2

theorem at_birth (ℓ : ℕ) (i : ↥E) :
    home m ℓ i.val.1 (anchor A E ℓ (.inr i)) = i.val.2 :=
  mem_tile.mp (center_mem ..)

theorem at_stop (ℓ : ℕ) {i : ↥L.nodes} (hi : Sum.inr i ∈ A) :
    home m ℓ i.val.1 (anchor A E ℓ (.inl ⟨_,hi⟩)) = i.val.2 :=
  mem_tile.mp (position_mem L ℓ (.inr i))

variable (hl : Regular L)
    (hd : (A : Set L.Index).Pairwise fun i j =>
      Disjoint (Frontier.Letter.Physical.below L i) (Frontier.Letter.Physical.below L j))
    (hn : ∀ x ∈ A, ∃ i, x = Sum.inr i)

def placement (ℓ N : ℕ) (hl : Regular L)
    (hd : (A : Set L.Index).Pairwise fun i j =>
      Disjoint (Frontier.Letter.Physical.below L i) (Frontier.Letter.Physical.below L j))
    (hn : ∀ x ∈ A, ∃ i, x = Sum.inr i) : Placement (register A E) (↥A ⊕ ↥E) where
  event := univ.image Sum.inr
  birth := birth A E
  pos i := loc m ℓ N (anchor A E ℓ i)
  cell j i := home m ℓ j (anchor A E ℓ i)
  inherit_cell _ _ := home_next ..
  stopped := by
    intro j z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨_,hj,ht⟩ := mem_filter.mp hi
    subst j
    exact ⟨.inl ⟨_,ht⟩,by simp,rfl,at_stop A E ℓ ht⟩
  new_cell := by
    intro j z hz
    obtain ⟨y,hy,rfl⟩ := added_iff.mp hz
    let i : ↥E := ⟨(j,y),arrived.mp hy⟩
    refine ⟨.inr i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,rfl,?_⟩
    rw [home_next]
    exact congrArg (index 0 m) (at_birth A E ℓ i)
  root := by
    rintro (⟨x,hx⟩|i) hi
    · obtain ⟨i,rfl⟩ := hn x hx
      change home m ℓ i.val.1 (anchor A E ℓ (.inl ⟨_,hx⟩)) ∈ targets A i.val.1
      rw [at_stop]
      exact stop_name hx
    exact (hi (mem_image.mpr ⟨i,mem_univ _,rfl⟩)).elim
  antichain _ _ _ := unique_stop hl hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
