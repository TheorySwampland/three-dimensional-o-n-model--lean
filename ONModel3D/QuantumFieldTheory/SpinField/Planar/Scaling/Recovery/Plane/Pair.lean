module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Reflected and mixed pairings on a common realization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Filter MeasureTheory
open scoped Topology

variable {Ω : Type*} {J : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ}

/-- Test one of the two predictions against the raw opposite
observation. All identities concern actual conditional means. -/
theorem across (hj : J ≤ m) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (he : μ[X * Y | J] =ᵐ[μ] μ[X | J] * μ[Y | J]) :
    (∫ ω, (μ[X | J]) ω * Y ω ∂μ) = ∫ ω, X ω * Y ω ∂μ := by
  have hi : Integrable (μ[X | J] * Y) μ :=
    (hX.condExp (m := J) one_le_two).integrable_mul hY
  have hp : μ[μ[X | J] * Y | J] =ᵐ[μ] μ[X * Y | J] :=
    (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hi
      (hY.integrable one_le_two)).trans he.symm
  exact (integral_condExp hj).symm.trans
    ((integral_congr_ae hp).trans (integral_condExp hj))

omit [IsFiniteMeasure μ] in
theorem transpose (he : μ[X * Y | J] =ᵐ[μ] μ[X | J] * μ[Y | J]) :
    μ[Y * X | J] =ᵐ[μ] μ[Y | J] * μ[X | J] := by
  rwa [mul_comm Y,mul_comm (μ[Y | J])]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {s : Ξ → Ω}

omit [IsFiniteMeasure μ] in
theorem pull (hs : MeasurePreserving s ρ μ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ ξ, X (s ξ) * Y (s ξ) ∂ρ) = ∫ ω, X ω * Y ω ∂μ := by
  have hi : Integrable (X * Y) μ := hX.integrable_mul hY
  rw [← hs.map_eq] at hi ⊢
  exact (integral_map hs.measurable.aemeasurable hi.aestronglyMeasurable).symm

theorem pull_across (hs : MeasurePreserving s ρ μ) (hj : J ≤ m)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (he : μ[X * Y | J] =ᵐ[μ] μ[X | J] * μ[Y | J]) :
    (∫ ξ, (μ[X | J]) (s ξ) * Y (s ξ) ∂ρ) = ∫ ξ, X (s ξ) * Y (s ξ) ∂ρ := by
  rw [pull hs (hX.condExp (m := J) one_le_two) hY,across hj hX hY he,pull hs hX hY]

theorem pull_both (hs : MeasurePreserving s ρ μ) (hj : J ≤ m)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (he : μ[X * Y | J] =ᵐ[μ] μ[X | J] * μ[Y | J]) :
    (∫ ξ, (μ[X | J]) (s ξ) * (μ[Y | J]) (s ξ) ∂ρ) = ∫ ξ, X (s ξ) * Y (s ξ) ∂ρ := by
  rw [pull hs (hX.condExp (m := J) one_le_two) (hY.condExp (m := J) one_le_two),
    pull hs hX hY]
  exact (integral_congr_ae he.symm).trans (integral_condExp hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
