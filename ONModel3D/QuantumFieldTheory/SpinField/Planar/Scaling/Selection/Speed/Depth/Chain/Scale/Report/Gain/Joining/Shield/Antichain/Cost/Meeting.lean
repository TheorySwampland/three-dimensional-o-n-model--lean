module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Interest

/-! A retained site meeting a newly stopped letter consumes one previous active location. Its ancestor cannot be charged for another first meeting. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join

open Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open Recovery.Layer.Band.Tree (child offset)
open Translation.Placement (ancestor)
open Precision.Circuit.Roster (coreSites)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {m i j N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index} {x y : Site} {U V : Finset Site} {J : Finset (Grid m)}
    (hr : ∀ j y, L.Regular j y)
    (ha : (A : Set L.Index).Pairwise fun i j => Disjoint (below L i) (below L j))

set_option maxHeartbeats 800000

include hr ha in
theorem carry_interest (D : Finset Site) :
    ((U ∪ sites A j).image (index 0 m) ∪ D) ∩ interest A (j+1) ⊆
      ((U ∩ interest A j) \ sites A j).image (index 0 m) ∪ D := by
  intro y hy
  obtain ⟨hy,hi⟩ := mem_inter.mp hy
  rcases mem_union.mp hy with hy|hy
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨h₀,h₁⟩ := descendant hr ha hi
    exact mem_union_left _ (mem_image.mpr
      ⟨x,mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_union.mp hx).resolve_right h₁,h₀⟩,h₁⟩,rfl⟩)
  exact mem_union_right _ hy

include hr ha in
theorem carry_count (D : Finset Site) :
    (((U ∪ sites A j).image (index 0 m) ∪ D) ∩ interest A (j+1)).card +
      (U ∩ sites A j).card ≤ (U ∩ interest A j).card + D.card := by
  have hc := (card_le_card (carry_interest (U := U) (j := j) hr ha D)).trans
    ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _))
  have he := card_sdiff_add_card_eq_card (show U ∩ sites A j ⊆ U ∩ interest A j from
    fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,stops_inside (mem_inter.mp hx).2⟩)
  rw [show (U ∩ interest A j) \ (U ∩ sites A j) = (U ∩ interest A j) \ sites A j by
    ext; simp only [mem_inter,mem_sdiff]; grind] at he
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
