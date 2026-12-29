module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reduce

open Filter MeasureTheory Transport StatisticalMechanics
open scoped Topology RealInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : Ξ → SpinConfiguration 2}
    (hs : MeasurePreserving s ρ ν.toMeasure)

abbrev view (hs : MeasurePreserving s ρ ν.toMeasure) (A : Set Site) :=
  record ρ (pulled_le hs (Cell.information_le A))

theorem prediction_gap {f : SpinConfiguration 2 → ℝ} {z : Lp ℝ 2 ρ}
    (hf : MemLp f 2 ν.toMeasure) (hz : ⇑z =ᵐ[ρ] f ∘ s) (A B : Set Site) :
    dist ((view hs A).starProjection z) ((view hs B).starProjection z) ^ 2 =
      ∫ σ, (ν.toMeasure[f | Cell.information A] σ -
        ν.toMeasure[f | Cell.information B] σ) ^ 2 ∂ν.toMeasure := by
  have hp (C : Set Site) :
      (view hs C).starProjection z =
        embed hs ((record ν.toMeasure (Cell.information_le C)).starProjection (hf.toLp f)) :=
    Lp.ext ((project_sample hs (Cell.information_le C) hz hf).trans
      (project_field hs (Cell.information_le C) hf.coeFn_toLp).symm)
  rw [hp A,hp B,dist_eq_norm,← map_sub,(embed hs).norm_map,← real_inner_self_eq_norm_sq,L2.inner_def]
  have he (C : Set Site) :
      ⇑((record ν.toMeasure (Cell.information_le C)).starProjection (hf.toLp f)) =ᵐ[ν.toMeasure]
        ν.toMeasure[f | Cell.information C] :=
    (Scaling.Selection.Letter.Packet.Field.Plane.Projection.represents
      (Cell.information_le C) (hf.toLp f)).trans (condExp_congr_ae hf.coeFn_toLp)
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub
    ((record ν.toMeasure (Cell.information_le A)).starProjection (hf.toLp f))
    ((record ν.toMeasure (Cell.information_le B)).starProjection (hf.toLp f)),he A,he B]
    with σ hσ hA hB
  simp only [hσ,Pi.sub_apply,hA,hB,Real.inner_apply,sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reduce
end
