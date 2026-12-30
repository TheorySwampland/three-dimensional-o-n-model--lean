module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Angular.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Definition
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first variation of the polar angle follows from the radial
difference quotient and the addition formula for arctangent. The
divided slope is continuous even for an unchanged radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Angular

open Filter Metric Real Set
open scoped Topology ComplexConjugate

variable {a b α β c d r s t h B C K L ε : ℝ} {v z : ℂ}

open Shape (angle)
open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

def factor (w z : ℂ) : ℝ := 1 + ‖w‖/2 * (‖z‖/2)

def chord (w z : ℂ) : ℝ := (‖w‖/2-‖z‖/2) / factor w z

def speed (v : ℂ) (h : ℝ) (z : ℂ) : ℝ :=
  radialSpeed v h z / factor (spin v h z) z * dslope arctan 0 (chord (spin v h z) z)

private theorem factor_pos (w z : ℂ) : 0 < factor w z := by unfold factor; positivity

private theorem chord_self (z : ℂ) : chord z z = 0 := by simp [chord]

private theorem angle_sub (w z : ℂ) : angle w - angle z = 2 * arctan (chord w z) := by
  have hn : ‖w‖/2 * -(‖z‖/2) < 1 :=
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (by positivity))).trans_lt one_pos
  rw [angle,angle,← mul_sub,sub_eq_add_neg _ (arctan _),← arctan_neg,arctan_add hn,
    mul_neg,sub_neg_eq_add,← sub_eq_add_neg]
  rfl

theorem speed_eq (hz : z ≠ 0) (hd : denom v h z ≠ 0) :
    h * speed v h z = angle (spin v h z) - angle z := by
  let w := spin v h z
  have he : (‖w‖-‖z‖) / factor w z = 2 * chord w z := by
    unfold chord
    rw [← mul_div_assoc]
    ring
  have ht := sub_smul_dslope arctan 0 (chord w z)
  rw [smul_eq_mul,sub_zero,arctan_zero,sub_zero] at ht
  rw [speed,← mul_assoc,← mul_div_assoc,radialSpeed_eq hz hd,angle_sub]
  change (‖w‖-‖z‖) / factor w z * dslope arctan 0 (chord w z) = _
  rw [he,mul_assoc,ht]

theorem speed_zero (v : ℂ) (hz : z ≠ 0) :
    speed v 0 z = tilt v (direction z) := by
  have ht : (v*z).re = ‖z‖ * tilt v (direction z) := by
    rw [show v*z = (‖z‖:ℂ) * (v * direction z) by
      rw [mul_left_comm,norm_mul_direction],Complex.re_ofReal_mul]
    rfl
  have hi : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [speed,spin_zero,chord_self,dslope_same,(hasDerivAt_arctan 0).deriv,radialSpeed,
    numerator,denom_zero,spin_zero,ht]
  have hf : factor z z = 1+‖z‖^2/4 := by rw [factor]; ring
  rw [hf]
  norm_num
  field_simp
  ring

theorem continuousAt_speed (v : ℂ) (hz : z ≠ 0) :
    ContinuousAt (fun p : ℝ × ℂ => speed v p.1 p.2) (0,z) := by
  let w (p : ℝ × ℂ) := spin v p.1 p.2
  have hw : ContinuousAt w (0,z) := continuousAt_spin v z
  have hf : ContinuousAt (fun p : ℝ × ℂ => factor (w p) p.2) (0,z) := by
    unfold factor
    fun_prop
  have hc : ContinuousAt (fun p : ℝ × ℂ => chord (w p) p.2) (0,z) := by
    exact ContinuousAt.div (by fun_prop) hf (factor_pos _ _).ne'
  have hd : ContinuousAt (dslope arctan 0) 0 :=
    continuousAt_dslope_same.mpr (differentiableAt_arctan 0)
  refine ((continuousAt_radialSpeed v hz).div hf (factor_pos _ _).ne').mul
    (hd.comp_of_eq hc ?_)
  change chord (spin v 0 z) z = 0
  rw [spin_zero,chord_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Angular
