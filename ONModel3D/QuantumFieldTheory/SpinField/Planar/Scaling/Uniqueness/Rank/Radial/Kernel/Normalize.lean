module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint

/-! Recover the unit and the magnetic dimension continuously on the
cluster set. The axis readings at radii one and two do not require any
regularity of the choices of radial resolutions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial

open Critical Critical.Interaction Thermal QFTInfra.Foundation
open NonGaussian (betaChi)
open Collision (State)
open Equator.Rigid (line continuousOn_line)

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Crossing.Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))

include hν hS hp d

theorem unit_continuous : Continuous (fun x => (d x).unit.val) := by
  have hc : Continuous (fun x : ↥(clusterLaws ν S p) => line x.val 1) :=
    (continuousOn_line hν hS hp one_pos).domRestrict
  have he (x : ↥(clusterLaws ν S p)) : line x.val 1 = ((d x).unit.val ^ 2)⁻¹ := by
    rw [(d x).line one_pos, Real.one_rpow, one_div]
  have hn (x : ↥(clusterLaws ν S p)) : line x.val 1 ≠ 0 := by
    rw [he]
    exact inv_ne_zero (pow_pos (d x).unit.property 2).ne'
  refine (hc.inv₀ hn).sqrt.congr fun x => ?_
  rw [Pi.inv_apply, he, inv_inv, Real.sqrt_sq (d x).unit.property.le]

theorem normalized_continuous {n : ℕ} (l : Fin n → Fin 2) {y : Config 2 n}
    (hi : Function.Injective y) :
    Continuous (fun x => (d x).K n l y) := by
  have hc : Continuous (fun x : ↥(clusterLaws ν S p) => Equator.Magnetic.kernel x.val n l y) :=
    (Equator.Magnetic.continuousOn_kernel hν hS hp l hi).domRestrict
  refine (hc.mul ((unit_continuous hν hS hp d).pow n)).congr fun x => ?_
  exact (eq_div_iff (pow_pos (d x).unit.property n).ne').mp ((d x).probe_kernel l hi)

theorem dimension_continuous : Continuous Δ := by
  have hc : Continuous (fun x : ↥(clusterLaws ν S p) => line x.val 2) :=
    (continuousOn_line hν hS hp zero_lt_two).domRestrict
  have hr : Continuous (fun x => (2 : ℝ) ^ (-2 * Δ x)) := by
    refine (hc.mul ((unit_continuous hν hS hp d).pow 2)).congr fun x => ?_
    exact (eq_div_iff (pow_pos (d x).unit.property 2).ne').mp ((d x).line zero_lt_two)
  refine ((hr.log fun _ => (Real.rpow_pos_of_pos zero_lt_two _).ne').div_const
    (-2 * Real.log 2)).congr fun x => ?_
  rw [Real.log_rpow zero_lt_two]
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial
