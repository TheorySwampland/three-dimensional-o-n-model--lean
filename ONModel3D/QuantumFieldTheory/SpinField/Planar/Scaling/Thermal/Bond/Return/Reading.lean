module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Return.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Gauge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry

/-! The radial normalization is per real component. Passing to the
complex magnetic field introduces a factor two in the covariance,
on both the lattice and the limiting field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Collision Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Crossing (Spectrum)
open FirstZero.Orbit (change reading unitReading)
open Collision.Split (bump bump_at)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ} {μ : Spectrum} {x y : Point 2} {a : ℕ → Spacing}

def Radial.chargeUnit (d : Radial Q Δ μ) : Spacing :=
  ⟨d.unit.val / Real.sqrt 2, div_pos d.unit.property (by positivity)⟩

theorem Radial.charge_sq (d : Radial Q Δ μ) :
    d.chargeUnit.val ^ 2 = d.unit.val ^ 2 / 2 := by
  rw [chargeUnit]
  simp only [div_pow, Real.sq_sqrt zero_le_two]

theorem Radial.charge_pair (d : Radial Q Δ μ) (hxy : x ≠ y) :
    d.chargeUnit.val ^ 2 * (2 * Equator.Magnetic.kernel Q 2 ![0,0] ![x,y]) =
      powerKernel Δ x y := by
  have hp : 0 < d.unit.val := d.unit.property
  rw [d.charge_sq,d.pair hxy]
  field_simp

theorem Radial.charge_grid (d : Radial Q Δ μ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q))
    (hxy : x ≠ y) :
    Tendsto (fun i => grid ν (adjust d.chargeUnit (probeUnit ν S f)) (a i) x y)
      atTop (𝓝 (powerKernel Δ x y)) := by
  rw [← d.charge_pair hxy]
  refine ((Equator.Magnetic.grid_limit hν hS hf ha hl hxy).const_mul
    (d.chargeUnit.val ^ 2)).congr fun i => ?_
  simp only [grid, adjust, mul_pow, mul_assoc]

theorem Radial.charge_reading (d : Radial Q Δ μ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hxy : x ≠ y) :
    reading (change d.chargeUnit Q) 1 x y = powerKernel Δ x y := by
  have hp := (FirstZero.cluster_regular hν hS hf hQ).products
  have ho := Equator.Rigid.cluster_orthogonal hν hS hQ
  have ht := Equator.Rigid.pair_limit hν hS hf hQ x y hxy (bump x) (bump y)
    Rotation.radius Rotation.radius_tendsto (bump_at x) (bump_at y)
  rw [← d.charge_pair hxy]
  refine Tendsto.limUnder_eq ((ht.const_mul (d.chargeUnit.val ^ 2)).congr fun n => ?_)
  change _ = (moment (change d.chargeUnit Q) [bump x n] [bump y n]).re
  rw [change,moment_map_smul,moment_singleton,magnetic_pair_of_orthogonal ho hp]
  change _ = ((d.chargeUnit.val : ℂ) ^ 2 * _).re
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

theorem Radial.charge_one (d : Radial Q Δ μ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) :
    unitReading (change d.chargeUnit Q) 1 = 1 := by
  rw [unitReading,d.charge_reading hν hS hf hQ Pole.tip_ne_zero.symm,powerKernel,zero_sub]
  simp [Critical.Interaction.radius,Pole.tip_coord]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
