module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Label

/-! Factor the state on a disjoint union without imposing any
agreement between the native charts of the two components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open Mixed (Graph)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {M : Model F} {g f O : Graph}
    {U w : Atlas.Space} {t ρ α : Spacing} {K : ℝ} {n : ℕ}

namespace Cut

variable (b : Book κ) (L : Mark.Space ℝ →ₗ[ℝ] ℝ)
    (D : Module.End ℝ (κ → ℝ))

def left (g f : Graph) (i : Fin g.word.1) := position (pair g f) ⟨false,i⟩
def right (g f : Graph) (i : Fin f.word.1) := position (pair g f) ⟨true,i⟩

theorem inserted (g f : Graph) : Part g (union g f) ∧ Part f (union g f) :=
  ⟨fun i => ⟨left g f i,(pool_item (pair g f) false i).symm,(pool_pole (pair g f) false i).symm⟩,
    fun i => ⟨right g f i,(pool_item (pair g f) true i).symm,(pool_pole (pair g f) true i).symm⟩⟩

theorem pool_place {I : Type} [Fintype I] (g : I → Graph) (w : Atlas.Space)
    (j : I) (i : Fin (g j).word.1) :
    ((pool g).place w).2 (position g ⟨j,i⟩) = ((g j).place w).2 i := by
  simp only [Graph.place,pool_pole,pool_item]

theorem nodes (g f : Graph) (w : Atlas.Space) :
    Tree.nodes ((union g f).place w) = Tree.nodes (g.place w) ∪ Tree.nodes (f.place w) := by
  ext i
  rw [Tree.mem_nodes,mem_union,Tree.mem_nodes,Tree.mem_nodes]
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨⟨k,j⟩,rfl⟩ := (position (pair g f)).surjective j
    erw [pool_place (pair g f) w k j]
    cases k
    · exact Or.inl ⟨_,rfl⟩
    exact Or.inr ⟨_,rfl⟩
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact ⟨left g f j,pool_place (pair g f) w false j⟩
  exact ⟨right g f j,pool_place (pair g f) w true j⟩

theorem product (hf : Fit F) (hg : Legal F.protect F.ratio.val (g.place w).2)
    (hh : Legal F.protect F.ratio.val (f.place w).2)
    (hu : Legal F.protect F.ratio.val ((union g f).place w).2)
    (he : Mixed.Terminal.Separate F (g.place w) (f.place w)) :
    (union g f).state w b L D F = g.state w b L D F * f.state w b L D F := by
  have hv := (union g f).evaluates w b L D F hf hu
  rw [nodes] at hv
  have h₁ := part_rule b L D hf hg hu (inserted g f).1
  have h₂ := part_rule b L D hf hh hu (inserted g f).2
  exact ((he.insert hf).graft hf.one F.ratio_ge hv h₂).unique
    (h₁.clear (fun _ _ => id) _) hf.one F.ratio_ge

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch
end
