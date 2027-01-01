module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Marked

/-! The occupied sites are exactly the new witness positions. Their
coordinates are measured in the same chart as the stopped letters. -/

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


variable (ℓ N : ℕ) (hl : Regular L)
    (hd : (A : Set L.Index).Pairwise fun i j =>
      Disjoint (Frontier.Letter.Physical.below L i) (Frontier.Letter.Physical.below L j))
    (hn : ∀ x ∈ A, ∃ i, x = Sum.inr i)

local notation "π₀" => placement A E ℓ N hl hd hn
local notation "w₀" => size m ℓ N

theorem held (j : ℕ) (x : (↥A ⊕ ↥E)) :
    dist ((π₀).pos x) (Shield.Lattice.axis (w₀ (j+1)) ((π₀).cell j x)) ≤ w₀ (j+1)/2 :=
  (Shield.Lattice.locate _ _).le

theorem arrivals_layer (j : ℕ) (x : (↥A ⊕ ↥E)) :
    x ∈ (π₀).layer j ↔ ∃ z : ↥E, x = .inr z ∧ z.val.1 = j := by
  constructor
  · intro hx
    obtain ⟨he,hb⟩ := mem_filter.mp hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact ⟨z,rfl,hb⟩
  rintro ⟨z,rfl,hb⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨z,mem_univ _,rfl⟩,hb⟩

def mark (d : (↥A ⊕ ↥E)) (j : ℕ) (z : Site) : (↥A ⊕ ↥E) :=
  if hz : (j,z) ∈ E then .inr ⟨_,hz⟩ else d

theorem marked_layer (j : ℕ) (d : (↥A ⊕ ↥E)) :
    (π₀).layer j = (arrivals E j).image (mark A E d j) := by
  ext x
  rw [arrivals_layer]
  constructor
  · rintro ⟨⟨⟨i,z⟩,hz⟩,rfl,hi⟩
    change i = j at hi
    subst i
    exact mem_image.mpr ⟨z,arrived.mpr hz,by rw [mark,dite_eq_left hz]⟩
  intro hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact ⟨⟨(j,z),arrived.mp hz⟩,by rw [mark,dite_eq_left (arrived.mp hz)],rfl⟩

theorem layer_count (j : ℕ) : ((π₀).layer j).card ≤ (arrivals E j).card := by
  rcases ((π₀).layer j).eq_empty_or_nonempty with he|⟨d,_⟩
  · rw [he,card_empty]
    exact Nat.zero_le _
  rw [marked_layer A E ℓ N hl hd hn j d]
  exact card_image_le

theorem at_center (j : ℕ) (d : (↥A ⊕ ↥E)) (z : Site) (hz : z ∈ arrivals E j) :
    (π₀).pos (mark A E d j z) = Shield.Lattice.axis (w₀ (j+1)) z := by
  rw [mark,dite_eq_left (arrived.mp hz)]
  exact centerAt_eq m ℓ N (j+1) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
