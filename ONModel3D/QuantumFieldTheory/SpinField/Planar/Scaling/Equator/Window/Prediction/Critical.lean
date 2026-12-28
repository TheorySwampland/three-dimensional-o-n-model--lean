module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Construction of a predictor profile from the critical arm and finite-length growth estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (free_at_chi betaChi_pos boxSum_pos)
open Thermal.Dose (OneArm arm)
open Thermal (m_betaChi)
open Thermal.Reheat (Growth)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {η c B : ℝ}

theorem one_arm (hμ : IsFreeBoundaryState betaChi μ) (ht : Current.BoundedTwist) :
    OneArm μ := by
  obtain ⟨K,hK,h⟩ := Stress.Fixed.Construction.WallGate.cost_inner ht
  exact Thermal.Dose.oneArm_of_cost hμ hK (Filter.eventually_atTop.mpr ⟨2,h⟩)

theorem regular (hμ : IsFreeBoundaryState betaChi μ) (hc : 0 < c)
    (hg : Growth η c B) (R : ℕ) :
    NonGaussian.Charge.Regular (boxSum μ) (3/2 + min η (1/2)) c⁻¹ R := by
  rw [free_unique hμ free_at_chi]
  intro r hr hrR
  have hh := (hg betaChi ⟨half_le_self betaChi_pos.le,le_rfl⟩ r R hr hrR
    (by rw [m_betaChi,mul_zero]; norm_num)).1
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  have hu := Real.rpow_le_rpow_of_exponent_le
    ((one_le_div hp).mpr (Nat.cast_le.mpr hrR))
    (show 3/2 + min η (1/2) ≤ 3/2 + η by linarith only [min_le_left η (1/2)])
  have hq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hc.le)
    (boxSum_pos free_at_chi r).le
  rw [show (r:ℝ)/R = ((R:ℝ)/r)⁻¹ by rw [inv_div],
    Real.inv_rpow (by positivity),← mul_inv,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
  exact hq.trans hh

/-- All scales use the original critical susceptibility. The two
properties come from the arm bound and the lower growth power. -/
theorem exists_profile (hμ : IsFreeBoundaryState betaChi μ) (ha : OneArm μ)
    (hη : 0 < η) (hc : 0 < c) (hg : Growth η c B) :
    ∃ D C ν : ℝ, 1 ≤ D ∧ Profile (fun t => D * magnetic μ t) C ν ∧
      ∀ t, arm betaChi (box t) 0 ≤ D * magnetic μ t := by
  obtain ⟨D,hD,hA⟩ := arm_envelope hμ ha
  obtain ⟨C,hC⟩ := magnetic_profile hμ (inv_pos.mpr hc)
    (show 3/2 < 3/2 + min η (1/2) from lt_add_of_pos_right _ (lt_min hη (by norm_num)))
    (by linarith only [min_le_right η (1/2)]) (regular hμ hc hg) hD
  exact ⟨D,C,_,hD,hC,hA⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
