module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Selection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The critical row already has compact positive-time radial
flow at every measured magnetic cluster. Neither the thermal
comparison nor a spin decomposition is used. -/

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
open Equator.Rigid (Measured Growth)
open Bond.Stationary (spinLaw)
open Equator.Law (dimension)

theorem geometry (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hs : Scales Q Δ)
    (hc : Conformal (Equator.Magnetic.kernel Q) Δ) :
    Leg.Geometry (normalizedKernel Q) Δ := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  obtain ⟨hl,_,hu,_⟩ := hg.calibrated hν hS hf h.cluster hs
  have hP : spinLaw Q ∈ Reheat.family S :=
    ⟨_,_,_,Bond.Stationary.row hν hS hf h hu⟩
  rw [← Bond.Stationary.kernel hν hS hf h.cluster hu]
  refine Infrared.Sphere.geometry hS hP (Bond.Stationary.spin_scales hu hs)
    (by linarith only [hg.gap,hl]) ?_
  rw [Bond.Stationary.kernel hν hS hf h.cluster hu]
  exact Equator.Rigid.normalized_conformal hc

theorem critical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hs : Scales Q Δ)
    (hc : Conformal (Equator.Magnetic.kernel Q) Δ) :
    Leg.Geometry (normalizedKernel Q) Δ ∧
    (∀ p : ℝ, FiniteDimensional ℝ (Band (magneticExtension (normalizedKernel Q)) Δ p)) ∧
    ∀ t ∈ Set.Ioo (0:ℝ) 1, IsCompactOperator (flow (magneticExtension (normalizedKernel Q)) Δ t) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hf h.cluster
  have he := geometry hν hS hf h hs hc
  exact ⟨he,finite hν hS hf Current.bounded_twist h hs hu he,
    fun _ ht => compact hν hS hf Current.bounded_twist h hs hu he ht.1 ht.2⟩

theorem measured (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f) :
    let d := dimension f Q
    Leg.Geometry (normalizedKernel Q) d ∧
    (∀ p : ℝ, FiniteDimensional ℝ (Band (magneticExtension (normalizedKernel Q)) d p)) ∧
    ∀ t ∈ Set.Ioo (0:ℝ) 1, IsCompactOperator (flow (magneticExtension (normalizedKernel Q)) d t) := by
  obtain ⟨u,h⟩ := (Uniqueness.realizes_iff hν hS hf).mp hQ
  obtain ⟨_,hs,hc⟩ := hw.primary hν hS hf hQ
  exact critical hν hS hf h hs hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale
end
