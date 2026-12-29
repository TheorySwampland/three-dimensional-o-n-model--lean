module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Equality
import ONModel3D.StatisticalMechanics.PhaseDiagram.Isotropic
import Mathlib.MeasureTheory.Group.Integral

/-! Integrals of local observables on the free cube are invariant under
rotations of all spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed
open Critical Critical.Interaction NonGaussian StatisticalMechanics MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open Construction (freeCube)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {β : ℝ}

variable {X Y : Observable} {n : ℕ}

theorem integral_freeCube_rotate (hX : Measurable X) (hx : DependsOn X (box n : Set Site))
    (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) :
    (∫ σ, X (rotateConfig O σ) ∂(freeCube β n).toMeasure) = ∫ σ, X σ ∂(freeCube β n).toMeasure := by
  let Λ := box (4 * n)
  let τ := exterior (N := 2) 0
  have hd : DependsOn X (Λ : Set Site) := dependsOn_box_mono (by omega : n ≤ 4 * n) hx
  have hf (η : Pattern 2 Λ) :
      X (rotateConfig O (fillRegion Λ τ η)) =
        X (fillRegion Λ τ (rotatePattern O Λ η)) := by
    rw [← rotate_fill]
    apply hd
    intro x hx'
    simp only [fillRegion, dite_eq_left (show x ∈ Λ from hx')]
  have hm : Measurable (fun σ => X (rotateConfig O σ)) := hX.comp (rotateConfig O).measurable
  rw [freeCube, volumeLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill _ _).measurable.aemeasurable hm.aestronglyMeasurable,
    integral_map (continuous_fill _ _).measurable.aemeasurable hX.aestronglyMeasurable,
    integral_patternLaw, integral_patternLaw]
  have he := rotate_expectation O β Λ 0 (fun η => X (fillRegion Λ τ η))
  have h0 : O ∘ (0 : Site → SpinSpace 2) = 0 := by ext x; simp
  rw [h0] at he
  exact (congrArg (finiteExpectation β Λ 0) (funext hf)).trans he.symm

namespace Calibrated

open Stress.Fixed.Calibrated

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
  {z : Spacing → Spacing} {D : Calibration}

end Calibrated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
