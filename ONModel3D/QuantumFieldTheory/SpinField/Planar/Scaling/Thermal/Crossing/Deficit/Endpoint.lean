module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Fixed

/-! The endpoint of the coarse dimension interval is characterized
by a pure two-point contact. At that endpoint a nonzero line would
spend the same positive amount on every geometric annulus. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Equator.Orbit (gain_eq_rpow act_eq_of_scales)
open Equator.Magnetic (kernel)
open Equator.Rigid (line line_order line_timeAct axialMeasure_exists)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ}

theorem scaled_line (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hs : Scales Q Δ) {r : ℝ} (hr : 0 < r) :
    line Q r = r ^ (-2 * Δ) * line Q 1 := by
  have he := line_timeAct hν hS hf hQ (Real.log r) one_pos
  rw [mul_one,Real.exp_log hr,gain_eq_rpow hν hS hf hQ hs,
    Equator.Orbit.timeAct,act_eq_of_scales hν hS hf hQ hs] at he
  simp only [Selection.Speed.spacing,Real.exp_neg,Real.exp_log hr,Real.inv_rpow hr.le] at he
  rw [he,inv_pow,← Real.rpow_mul_natCast hr.le,← Real.rpow_neg hr.le,
    show -(Δ * ↑(2:ℕ)) = -2 * Δ by push_cast; ring]

theorem endpoint_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hs : Scales Q (3/2)) :
    line Q 1 = 0 := by
  refine tendsto_nhds_unique tendsto_const_nhds
    ((summable_line hν hS hf hQ).tendsto_atTop_zero.congr fun j => ?_)
  have he (t : ℝ) (ht : 0 < t) : t^3 * line Q t = line Q 1 := by
    rw [scaled_line hν hS hf hQ hs ht,show -2 * (3/2:ℝ) = -↑(3:ℕ) by norm_num,
      Real.rpow_neg ht.le,Real.rpow_natCast,mul_inv_cancel_left₀ (pow_ne_zero _ ht.ne')]
  exact he _ (by positivity)

theorem contact_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) :
    (∀ x y : Point 2, x ≠ y → kernel Q 2 ![0,0] ![x,y] = 0) ↔ Scales Q (3/2) := by
  refine ⟨contact_scales hν hS hf hQ,fun hs x y hxy => ?_⟩
  rw [Equator.Rigid.radial hν hS hf hQ hxy,
    scaled_line hν hS hf hQ hs (Collision.radius_pos (sub_ne_zero.mpr hxy)),
    endpoint_zero hν hS hf hQ hs,mul_zero]

theorem strict_of_nonendpoint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) (hQ : Q ∈ clusterLaws ν S f)
    (hs : ¬ Scales Q (3/2)) :
    HasNonGaussianMarginal Q ∧
      ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ g : Fin 4 → RealTest, IsQuartet g →
        fourthCumulant Q e g < 0 := by
  rw [← contact_iff hν hS hf hQ] at hs
  push Not at hs
  obtain ⟨x,y,hxy,h⟩ := hs
  exact strict_of_pair hν hS hf ht hQ hxy h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
