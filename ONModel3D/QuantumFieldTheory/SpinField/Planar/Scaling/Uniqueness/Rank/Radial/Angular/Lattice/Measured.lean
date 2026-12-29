module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Measured

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Every realization of a magnetic cluster law supplies such a mesh.
Both tests use the same magnetic unit and spacing. -/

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

open StatisticalMechanics.PhaseDiagram
open Thermal.Infrared.Replica.Matching (charge)
open NonGaussian (twoPoint betaChi)
open NonGaussian.Dipole (corr)
open Thermal.Dose
namespace Lattice

variable {α M : ℝ} {ν : Thermal.Bond.State}

open Equator.Rigid (Measured normalizedKernel Growth)
open Equator.Law (dimension)
open Wall.Read (gain)
open Stress.Shear.Net.Quadrature (tile)

variable {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2}

theorem measured (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q) :
    ∃ α : ℝ, Nonempty (Mesh ν (normalizedKernel Q) (dimension f Q) α) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  obtain ⟨hl,_,hp,_⟩ := hg.calibrated hν hS hf h.cluster (hw.primary hν hS hf h.cluster).2.1
  have hh : 0 < gain Q := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  obtain ⟨α,C,hα,hα',hC,hb⟩ := power hν hS hf hw h hh
  let a i := reciprocal (u i) (h.pos i)
  refine ⟨α,⟨{
    active := (Wall.Read.Word.experiment hν u).active.exists.choose_spec
    free := hν
    dimension := by linarith only [hl,hg.gap]
    lower := hα
    upper := hα'
    sites := fun i => tile (a i)
    measurable := fun i => measurable_translationSite (a i)
    unit := fun i => gain Q * (probeUnit ν S f (a i)).val
    pos := fun i => mul_pos hh (probeUnit ν S f (a i)).property
    control := ⟨C,hC,hb⟩
    limit := fun z hz q => reading_limit hν hS hf h z hz q
  }⟩⟩

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
