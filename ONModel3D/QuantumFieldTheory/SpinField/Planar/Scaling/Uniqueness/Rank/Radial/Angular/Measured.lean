module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Critical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The signed insertion profile is available on each critical
magnetic cluster law. In particular the estimate does not require any
thermal identification of bond records. -/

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

open NonGaussian (betaChi twoPoint)
open NonGaussian.Dipole (corr)
open Thermal.Infrared.Replica.Matching (charge)
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open Wall.Read (gain)
open Stress.Shear.Net.Quadrature (tile position_tendsto)
variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2}

open Equator.Rigid (Growth)

theorem profile (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f) :
    Profile (normalizedKernel Q) (dimension f Q) ∧ dimension f Q ≤ 3/4 := by
  obtain ⟨u,h⟩ := (realizes_iff hν hS hf).mp hQ
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  obtain ⟨hl,hu,hp,_⟩ := hg.calibrated hν hS hf hQ (hw.primary hν hS hf hQ).2.1
  have hh : 0 < gain Q := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  exact ⟨⟨(Thermal.Dose.Sphere.Scale.measured hν hS hf hw hQ).1,
    by linarith only [hl,hg.gap],estimate hν hS hf hw h hh⟩,by linarith only [hu,hg.gap]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
