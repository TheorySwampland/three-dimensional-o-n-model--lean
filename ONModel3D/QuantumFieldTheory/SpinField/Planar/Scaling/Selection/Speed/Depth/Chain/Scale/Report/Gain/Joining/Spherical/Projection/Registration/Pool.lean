module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Face

/-! Collect finite families of mixed words without changing a single
chart. Each occurrence in the pooled graph retains its own index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


variable [Fintype J]

abbrev Occurrence (g : J → Graph) := Σ j, Fin (g j).word.1

def pool (g : J → Graph) : Graph :=
  let e := (Fintype.equivFin (Occurrence g)).symm
  ⟨⟨Fintype.card (Occurrence g),fun i => (g (e i).1).word.2 (e i).2⟩,
    fun i => (g (e i).1).pole (e i).2, fun i => (g (e i).1).unit (e i).2⟩

def position (g : J → Graph) : Occurrence g ≃ Fin (pool g).word.1 :=
  Fintype.equivFin _

theorem pool_item (g : J → Graph) (j : J) (i : Fin (g j).word.1) :
    (pool g).word.2 (position g ⟨j,i⟩) = (g j).word.2 i := by
  change (fun x : Occurrence g => (g x.1).word.2 x.2)
    ((position g).symm (position g ⟨j,i⟩)) = _
  rw [Equiv.symm_apply_apply]

theorem pool_pole (g : J → Graph) (j : J) (i : Fin (g j).word.1) :
    (pool g).pole (position g ⟨j,i⟩) = (g j).pole i := by
  change (fun x : Occurrence g => (g x.1).pole x.2)
    ((position g).symm (position g ⟨j,i⟩)) = _
  rw [Equiv.symm_apply_apply]

theorem pool_point (g : J → Graph) (j : J) (i : Fin (g j).word.1) :
    (pool g).point (position g ⟨j,i⟩) = (g j).point i := by
  rw [Graph.point,pool_pole,pool_item]
  rfl

theorem pool_initial (g : J → Graph) (j : J) (i : Fin (g j).word.1) :
    (pool g).initialScale (position g ⟨j,i⟩) = (g j).initialScale i := by
  rw [Graph.initialScale,pool_item]
  rfl

theorem pool_final (g : J → Graph) (j : J) (i : Fin (g j).word.1) :
    (pool g).finalScale B (position g ⟨j,i⟩) = (g j).finalScale B i := by
  rw [Graph.finalScale,pool_item]
  rfl

theorem pool_hole (g : J → Graph) (j : J) (i : Fin (g j).word.1) :
    (pool g).holeScale D (position g ⟨j,i⟩) = (g j).holeScale D i := by
  rw [Graph.holeScale,pool_item]
  rfl

theorem pool_length (g : J → Graph) : (pool g).word.1 = ∑ j, (g j).word.1 := by
  change Fintype.card (Occurrence g) = _
  simp only [Occurrence,Fintype.card_sigma,Fintype.card_fin]

theorem pool_count (g : J → Graph) : count (pool g).word.2 = ∑ j, count (g j).word.2 := by
  unfold count
  rw [← Equiv.sum_comp (position g),Fintype.sum_sigma]
  simp only [pool_item]


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
