module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Selection

/-! The endpoint ground vector of every measured magnetic cluster law is nonzero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Thermal.Dose.Leg (Geometry)
open scoped Topology InnerProductSpace ComplexConjugate

open NonGaussian (betaChi)
open Thermal.Dose.Recovery (candidate)
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open Thermal.Infrared (Channel)

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}

theorem ground_ne (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f)
    (g : Geometry (normalizedKernel Q) (dimension f Q)) :
    Channel.ground g (candidate f Q) ≠ 0 := by
  obtain ⟨u,h⟩ := (realizes_iff hν hS hf).mp hQ
  obtain ⟨_,hl⟩ := Thermal.Bond.Single.Outer.level hν hS hf hw h g
  exact hl.nonzero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level
end
