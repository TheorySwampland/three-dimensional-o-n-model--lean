module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Limit

/-! The lattice determinant bound gives a finite rank for
every magnetic band and compactness at every positive radial
time before a scalar energy or heat direction has been chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale

open Critical Filter MeasureTheory NonGaussian Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Insertion.Radial (Word energy)
open Endpoint (raw centers steps steps_upper steps_limit steps_pos Represents Layout
  outerWidth grows mesh_limit outer pairing)
open NonGaussian.Threshold (boxDensity)
open Equator.Rigid (line normalizedKernel)
open Uniqueness (Realizes)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {Δ t : ℝ}
    {m : ℕ} {y : Config 2 m} {z : Spacing → Spacing}

open Stress.Insertion.Radial
open QFTInfra.CFT

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Current.BoundedTwist)
include hν hS hf ht

theorem count :
    ∃ C ≥ (1:ℝ), ∀ {u : ℕ → ℕ} {Q : FieldLaw 2} {Δ : ℝ},
      Realizes ν S f u Q → Scales Q Δ → 0 < line Q 1 → Leg.Geometry (normalizedKernel Q) Δ →
      ∀ p : ℝ, FiniteDimensional ℝ (Band (magneticExtension (normalizedKernel Q)) Δ p) ∧
      (Module.finrank ℝ (Band (magneticExtension (normalizedKernel Q)) Δ p) : ℝ) ≤
        Real.exp 1 * C^2 * (256:ℝ)^(2*p) := by
  obtain ⟨C,hC,hw⟩ := Wall.continuousEstimate ht
  refine ⟨C,hC,?_⟩
  intro u Q Δ h hs hu hg p
  refine Volume.dimension_of_rate hg.conformal hg.bounded (one_pos.trans_le hC) ?_ p
  have he : spin (magneticExtension (normalizedKernel Q)) = normalizedKernel Q :=
    funext fun m => funext (magneticExtension_spin (normalizedKernel Q) m)
  rw [he]
  exact determinant hν hS hf h hs hu ht (one_pos.trans_le hC) hw

variable (h : Realizes ν S f u Q) (hs : Scales Q Δ)
    (hu : 0 < line Q 1) (hg : Leg.Geometry (normalizedKernel Q) Δ)
include h hs hu hg

theorem finite (p : ℝ) :
    FiniteDimensional ℝ (Band (magneticExtension (normalizedKernel Q)) Δ p) := by
  obtain ⟨_,_,hC⟩ := count hν hS hf ht
  exact (hC h hs hu hg p).1

theorem compact (hp : 0 < t) (hl : t < 1) :
    IsCompactOperator (flow (magneticExtension (normalizedKernel Q)) Δ t) :=
  Volume.flow_compact hg.conformal hg.bounded (finite hν hS hf ht h hs hu hg) hp hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale
end
