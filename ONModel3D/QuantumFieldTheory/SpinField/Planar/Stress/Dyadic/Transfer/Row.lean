module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.MeanAbs

/-! First-moment version of the rigid-motion comparison. This form also
applies to rows whose error estimates have different exceptional sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {I : Type} [Fintype I] {T : Grid.Table I} {ν : Grid.Law} {E F : ℝ}

local notation "Sample" => SpinConfiguration 2 × (I × Fin 2 → ℝ)
local notation "μ" => ν.toMeasure.prod (Grid.noise I)

def observedTable (T : Grid.Table I) (ν : Grid.Law)
    (z : SpinConfiguration 2 × (I × Fin 2 → ℝ)) : Table I :=
  Table.ofPosterior T.pos ν T.signal T.velocity (Grid.report T z.1 z.2)

theorem MotionBound.of_rows (p : Part) (U : ∀ z : Sample, Ordered (observedTable T ν z))
    (hF : 0 ≤ F)
    (hv : ∀ j a b, MeanAbs μ (fun z =>
      vertexChain (affineJet (polarization p)) (T.pos j) (probe a) (probe b) *
        (U z).totalPair j a b) E)
    (he : ∀ j k, j ≠ k → ∀ a b d, MeanAbs μ (fun z =>
      edgeChain (affineJet (polarization p)) (affineFlux (polarization p) 0) (T.pos j) (T.pos k)
        (probe a) (probe b) (probe d) * (U z).totalTriple j k a b d) F) :
    MotionBound T ν p (36 * Fintype.card I * E + 108 * (Fintype.card I : ℝ) ^ 2 * F) := by
  have hi := MeanAbs.vertex (J := affineJet (polarization p)) U hv
  have hj := MeanAbs.edge (J := affineJet (polarization p)) U
    ((affine_closed (polarization_trace p)).potential 0).2 hF he
  have h := hi.add hj
  exact ⟨_, h.integrable.abs, .of_forall fun _ => le_rfl, h.bound⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
