module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Level.Reduction

/-! The only input from the two-copy expansion is the sign of the
inner product of two concrete finite insertion chains. The underlying
test windows, the initial family, and all operators are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Initial (roots seeded in_skew)
open Level (front Orbit cone)
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open Thermal.Dose.Recovery (candidate)
open Thermal.Infrared.Channel (ground)
open NonGaussian (betaChi)

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}

def Paired (p : Profile K Δ) (hu : Δ ≤ 3/4) :=
  ∀ x, Orbit p hu (roots K Δ) x → ∀ y, Orbit p hu (roots K Δ) y → 0 ≤ ⟪x,y⟫_ℝ

theorem Paired.line (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f)
    {p : Profile (normalizedKernel Q) (dimension f Q)} {hu : dimension f Q ≤ 3/4}
    (h : Paired p hu) (g : Geometry (normalizedKernel Q) (dimension f Q)) :
    front (normalizedKernel Q) (dimension f Q) (candidate f Q) =
      ℝ ∙ ground g (candidate f Q) :=
  Level.reduction hν hS hf hw hQ
    (Level.orbit_preserved p hu (in_skew p hu))
    (Level.cone_seeded p hu (seeded p.geometry)) (Level.orbit_acute h) g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
