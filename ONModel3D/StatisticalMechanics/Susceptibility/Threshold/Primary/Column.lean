module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Measured
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Measured

/-! Angular column tests for a primary law reached on just one mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary

open QuantumFieldTheory.SpinField Filter MeasureTheory QFTInfra.Foundation
open Critical Planar.Scaling Planar.Scaling.Thermal
open Critical.Interaction hiding radius
open Planar.Stress Planar.Stress.Insertion.Radial Planar.Stress.Geometry
open NonGaussian (betaChi twoPoint)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel Growth)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial
open scoped Topology InnerProductSpace
open Angular.Level (front Bottom)
open Dose.Leg (Magnetic Geometry)
open Dose.Neutral.Dipole (vacuum base amplitude)
open Dose.Recovery (candidate response)
open Bond.Stationary (spinLaw)
open Planar.Stress.Fusion.Odd (Full)
open Infrared.Channel (ground)

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hQ : Q ∈ primaryLaws ν S f)
include hν hS hf hQ

open Dose.Neutral.Fourier (Label)

theorem column
    (p : Angular.Profile (normalizedKernel Q) (dimension f Q)) (hu : dimension f Q ≤ 3/4)
    (g : Geometry (normalizedKernel Q) (dimension f Q)) {d : ℝ}
    {x : Magnetic (normalizedKernel Q) (dimension f Q)}
    (hd : candidate f Q < d) (he : Eigen (magneticExtension (normalizedKernel Q)) (dimension f Q) d x)
    (hn : x ∈ Dose.Leg.Insert.neutral (normalizedKernel Q) (dimension f Q))
    (hc : ⟪x,vacuum (normalizedKernel Q) (dimension f Q)⟫_ℝ = 0)
    (hp : ∀ s, 0 < s → s < 1/4 → ∀ a : Label 0,
      p.Positive hu s x (a.read (normalizedKernel Q) (dimension f Q))) :
    Infrared.Wedge.Inserts d (candidate f Q) x (ground g (candidate f Q)) := by
  obtain ⟨hl,_,ht,_⟩ := standard hν hS hf hQ
  obtain ⟨_,r,hr,_⟩ := spectral hν hS hf hQ
  exact Angular.Column.bridge hν hS hf hQ.1 r hr p hu g
    (zero_lt_one.trans_le hl) ht hd he hn hc hp

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary
end
