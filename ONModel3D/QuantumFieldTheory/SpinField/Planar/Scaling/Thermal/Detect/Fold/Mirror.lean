module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Positive

/-!
# Folded domination implies domination of a transverse mirror norm
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open Displacement.Odd

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}

open QFTInfra.LatticeMaximalCorrelation (axisReflection)

theorem Dominates.integral (h : Dominates Y X) (hν : Row β ν) :
    (∫ ω, X ω ∂ν.toMeasure) ≤ ∫ ω, Y ω ∂ν.toMeasure := by
  obtain ⟨hy,hx⟩ := h.continuous
  exact sub_nonneg.mp (by
    rw [← integral_sub (hy.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hx.integrable_of_hasCompactSupport (.of_compactSpace _))]
    exact Positive.integral h.sub hν)

theorem Dominates.mirror_le (h : Dominates Y X) (hν : Row β ν) (s : ℕ) :
    mirror ν X s ≤ mirror ν Y s :=
  Real.sqrt_le_sqrt (Dominates.integral (h.mul (h.turn s)) hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold
end
