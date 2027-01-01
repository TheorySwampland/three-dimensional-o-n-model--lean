module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Arm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A fixed reduction of the replacement radius costs only a constant. This bound holds without choosing a new magnetic normalization for each radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open NonGaussian.Threshold (axial axial_pos axial_antitone boxDensity boxSum_mono)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth growth_of_contact)
open Equator.Rigid (axialUnit axialUnit_exact)
open Stress.Fixed
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous hole)
open Thermal.Dose (arm)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {b : Spacing}
    {α C L H : ℝ} {q m : ℕ}

theorem reduced (g : Growth ν α C) (hH : 1 ≤ H) (hq : 1 ≤ q) (hm : 1 ≤ m)
    (hh : (m:ℝ) ≤ H*q) : boxDensity ν q ≤ H^3 * C * axial ν m := by
  rw [mul_assoc]
  rcases le_total m q with h|h
  · have hC := zero_le_one.trans g.constant
    exact (g.density q hq).2.trans ((mul_le_mul_of_nonneg_left
      (axial_antitone g.free h) hC).trans (le_mul_of_one_le_left
        (mul_nonneg hC (axial_pos g.free _).le) (one_le_pow₀ hH)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (g.density m hm).2
    (pow_nonneg (zero_le_one.trans hH) _))
  have ht : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hu : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  rw [boxDensity,boxDensity,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_right_comm (H^3),mul_comm _ (boxSum ν m),← mul_pow]
  exact mul_le_mul (boxSum_mono g.free h) (pow_le_pow_left₀ ht.le hh _) (by positivity)
    (NonGaussian.Threshold.boxSum_pos g.free _).le

theorem uniform_arm (hν : IsFreeBoundaryState betaChi ν) (hH : 1 ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b : Spacing) (q : ℕ), 5 ≤ q → (meshRadius b:ℝ) ≤ H*q →
      (axialUnit hν b).val * arm betaChi (box (q - 1)) 0 ≤ K := by
  obtain ⟨α,C,hg⟩ := growth_of_contact hν Current.bounded_twist (Current.Twist.contact_bounds hν)
  obtain ⟨D,hD,hd⟩ := Stress.Fixed.Construction.WallGate.heatedPinning Current.bounded_twist
  have hC := zero_lt_one.trans_le hg.constant
  have hh := zero_lt_one.trans_le hH
  refine ⟨32*D * Real.sqrt ((H^3*C)*2),by positivity,fun b q hq hm => ?_⟩
  have hr : 0 < q / 5 := by omega
  have hw := Stress.Fixed.Shell.Arm.estimate hν
    (hd _ Threshold.betaChi_pos.le le_rfl _ hr).1 hD hr
    (show 5*(q/5) ≤ q by omega) (by omega)
  have ha := (axialUnit hν b).property
  refine (mul_le_mul_of_nonneg_left hw ha.le).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  have hv := NonGaussian.Threshold.boxDensity_pos hν (show 1 ≤ q by omega)
  change (_ * Real.sqrt (boxDensity ν q))^2 ≤ _
  rw [mul_pow,Real.sq_sqrt hv.le,Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (reduced hg hH (by omega) (le_max_left _ _) hm)
    (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := axialUnit_exact hν b
  rw [← mul_div_assoc,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),one_mul] at he
  exact he.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
