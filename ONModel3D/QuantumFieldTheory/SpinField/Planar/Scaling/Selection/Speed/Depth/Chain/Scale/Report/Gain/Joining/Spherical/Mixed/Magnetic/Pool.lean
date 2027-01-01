module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Reindex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Pair

/-! Mirrored families keep the exact occurrence indexing used
by the pooled graph, including the two entries of a patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Graph

open Projection.Registration (pool)
open scoped Classical

theorem mirror_pool {J : Type} [Fintype J] (g : J → Graph) :
    (pool g).mirror = pool (mirror ∘ g) := rfl

theorem mirror_union (g f : Graph) :
    (Projection.Registration.Patch.union g f).mirror =
      Projection.Registration.Patch.union g.mirror f.mirror := by
  have h : mirror ∘ Projection.Registration.Patch.pair g f = Projection.Registration.Patch.pair g.mirror f.mirror := by
    funext i
    cases i <;> rfl
  exact (mirror_pool (Projection.Registration.Patch.pair g f)).trans (congrArg pool h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Graph
end
