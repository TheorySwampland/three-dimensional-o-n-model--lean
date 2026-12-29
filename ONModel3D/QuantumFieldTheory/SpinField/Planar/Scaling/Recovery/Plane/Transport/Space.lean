module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Norm

/-! Spin and magnetic record spaces on a single coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Transport

open Critical Filter MeasureTheory
open Scaling.Selection.Letter.Packet.Field.Plane
open scoped Topology

variable {Ξ Ω : Type*} {I : MeasurableSpace Ω} [mΞ : MeasurableSpace Ξ]
    [m : MeasurableSpace Ω] {ρ : Measure Ξ} {ν : Measure Ω} {s : Ξ → Ω}

abbrev record (ν : Measure Ω) (_h : I ≤ m) := lpMeas ℝ ℝ I 2 ν

instance recordProjection (ν : Measure Ω) (hi : I ≤ m) :
    (record ν hi).HasOrthogonalProjection := by
  let : Fact (I ≤ m) := ⟨hi⟩
  exact inferInstanceAs (lpMeas ℝ ℝ I 2 ν).HasOrthogonalProjection

abbrev embed (h : MeasurePreserving s ρ ν) : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ρ :=
  Lp.compMeasurePreservingₗᵢ ℝ s h

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]

theorem project_sample (hs : MeasurePreserving s ρ ν) (hi : I ≤ m)
    {u : Lp ℝ 2 ρ} {X : Ω → ℝ} (hu : ⇑u =ᵐ[ρ] X ∘ s) (hx : MemLp X 2 ν) :
    ⇑((record ρ (pulled_le hs hi)).starProjection u) =ᵐ[ρ] (ν[X | I]) ∘ s :=
  sample_projection hs hi hu hx

omit [IsProbabilityMeasure ρ] in
theorem project_field (hs : MeasurePreserving s ρ ν) (hi : I ≤ m)
    {x : Lp ℝ 2 ν} {X : Ω → ℝ} (hx : ⇑x =ᵐ[ν] X) :
    ⇑(embed hs ((record ν hi).starProjection x)) =ᵐ[ρ] (ν[X | I]) ∘ s :=
  embedded hs ((Projection.represents hi x).trans (condExp_congr_ae hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Transport
end
