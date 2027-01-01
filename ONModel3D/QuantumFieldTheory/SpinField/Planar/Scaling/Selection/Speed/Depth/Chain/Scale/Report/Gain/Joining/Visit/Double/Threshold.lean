module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Select error bounds for all subsequent word readings and source insertions before the alphabet is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Filter
open Radial.Magnetic.Word.Collar (guard)
open Radial.Magnetic.Word.Fold.Potential.Exact (cutoff cutoff_pos)
open Radial.Magnetic.Word.Target (setup)
open Radial.Magnetic.Actual.Ancestor.Decay (actual)
open Radial.Magnetic.Actual.Bridge.Calibration (Bound)
open Report.Gain.Joining.Seed.Single (pair)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {hp : p ≠ 0} {hw : Equator.Rigid.Measured ν S p}
    {ε η ε' η' : ℝ}

def calibrationLevel (hν : IsFreeBoundaryState betaChi ν) :=
  max (Radial.Magnetic.Actual.Ancestor.Decay.actual hν).choose_spec.2.choose (Radial.Magnetic.Word.Fold.Potential.Exact.level hν)

theorem calibrationLevel_ge (hν : IsFreeBoundaryState betaChi ν) :
    Radial.Magnetic.Word.Fold.Potential.Exact.level hν ≤ calibrationLevel hν :=
  le_max_right ..

structure Tolerances (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (ε η : ℝ) : Prop where
  collar : ε ≤ (Radial.Magnetic.Word.Collar.guard hν Current.bounded_twist).choose
  target : ε ≤ (Radial.Magnetic.Word.Target.setup hν Current.bounded_twist).choose
  design : ε ≤ (choose_tolerance hν hS hp hw).choose
  reserve : η ≤ (pair hν).choose
  potential : ε ≤ cutoff hν
  calibration : Radial.Magnetic.Actual.Bridge.Calibration.Bound hν ε η (calibrationLevel hν)
  aperture : ε ≤ (Radial.Magnetic.Word.TreeJet.Thick.aperture hν).choose
  ring : ε ≤ (Radial.Magnetic.Word.TreeJet.Transfer.ring hν).choose

theorem tolerances (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) :
    ∀ᶠ ε' in 𝓝[>] (0:ℝ), ∀ᶠ η' in 𝓝[>] (0:ℝ), Limits hν ε' η' →
      ∀ {ε η : ℝ}, ε ≤ ε' → ε ≤ η → η ≤ η' → Tolerances hν hS hp hw ε η := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (Radial.Magnetic.Word.Collar.guard hν Current.bounded_twist).choose_spec.1),
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (Radial.Magnetic.Word.Target.setup hν Current.bounded_twist).choose_spec.1),
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (choose_tolerance hν hS hp hw).choose_spec.1),
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (cutoff_pos hν))]
    with ε' hc ht hd hc'
  filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (Radial.Magnetic.Actual.Ancestor.Exterior.ring hν).choose_spec.1),
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (pair hν).choose_spec.1)]
    with η' hb hr hlim ε η h₁ h₂ h₃
  exact ⟨h₁.trans hc,h₁.trans ht,h₁.trans hd,h₃.trans hr,h₁.trans hc',
    Radial.Magnetic.Actual.Bridge.Calibration.Bound.of_limits hlim hb h₂ h₃ (le_max_left ..),
    h₁.trans hlim.aperture,h₁.trans hlim.ring⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
