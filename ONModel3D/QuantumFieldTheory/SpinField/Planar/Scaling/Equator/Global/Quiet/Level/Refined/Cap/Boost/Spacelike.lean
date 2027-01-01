module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Axis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a spacelike point, a boost to time zero and its reciprocal
at the reflected point give the two planar radii d and 1/d. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost

open Rigid.Special.Axis.Dilation (Space Speed core unit)
open Thermal.Dose.Transport.Physical (inversion scaling clock turn disk)
open UniqueCFT.Geometry.Wedge (Motion Point Translation conjugate conjugate_mul conjugate_inv
  conjugate_mono)
open UniqueCFT.Modular.Inclusion (Ground Kinematics boostAt)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Real (exp log)
open scoped Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {U W : Motion H} {J : Conjugation H} {p q x y : Point}
    {u w σ t r : ℝ} {z : ℂ}

open UniqueCFT.Geometry.Wedge (boost ofSpaceTime)
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Cap (rotate)
open Corner (Circles)
open Twist.Fan (point polar)

private theorem pair {R : ℝ} (ht : |t| < R) :
    ∃ b > 0, ∃ d > (0:ℝ),
      boost b (ofSpaceTime t R 0) = plane (d • Complex.I) ∧
      boost b⁻¹ (ofSpaceTime (-t/(R^2-t^2)) ((R^2-t^2)⁻¹*R) 0) =
        plane (Corner.flip (d • Complex.I)) := by
  have hp : 0 < R+t := by linarith only [(abs_lt.mp ht).1]
  have hn := sub_pos.mpr (abs_lt.mp ht).2
  have hD : 0 < R^2-t^2 := by rw [sq_sub_sq]; exact mul_pos hp hn
  let d := Real.sqrt (R^2-t^2)
  let b := d / (R+t)
  have hd : 0 < d := Real.sqrt_pos.mpr hD
  have hb : 0 < b := div_pos hd hp
  have hd₂ : d^2 = R^2-t^2 := Real.sq_sqrt hD.le
  have h₁ : (R-t)/b = d := by
    rw [div_eq_iff hb.ne',show b = d/(R+t) from rfl,← mul_div_assoc,← sq,
      hd₂,eq_div_iff hp.ne']
    ring
  have h₂ : b*(R+t) = d := div_mul_cancel₀ _ hp.ne'
  have hf : Corner.flip Complex.I = Complex.I := by
    rw [Corner.flip_eq,Complex.norm_I,one_pow,inv_one,one_smul]
  refine ⟨b,hb,d,hd,?_,?_⟩
  · simp only [boost,ofSpaceTime,plane,Complex.smul_im,Complex.smul_re,Complex.I_re,
      Complex.I_im,smul_eq_mul,mul_zero,mul_one,h₁,h₂]
  simp only [Corner.flip_smul,hf,boost,ofSpaceTime,plane,Complex.smul_im,Complex.smul_re,
    Complex.I_re,Complex.I_im,smul_eq_mul,mul_zero,mul_one]
  have h₃ : R-t = d*b := (div_eq_iff hb.ne').mp h₁
  rw [← div_eq_inv_mul,neg_div,sub_neg_eq_add,← add_div,div_inv_eq_mul,div_mul_eq_mul_div,
    mul_comm (R+t) b,h₂,← sub_eq_add_neg,← sub_div,h₃,← hd₂]
  ext <;> field_simp

variable (K : Kinematics G) (S : Space G T V) (h : Speed G T)

include K S

theorem spacelike (hc : Circles G) (ht : |t| < ‖z‖) :
    Carries G (inversion h).image (event t z)
      (event (-t/(‖z‖^2-t^2)) ((‖z‖^2-t^2)⁻¹ • z)) := by
  obtain ⟨b,hb,d,hd,hi,ho⟩ := pair ht
  obtain ⟨a,_,ha⟩ := polar z le_rfl zero_le_one
  have hz : d • Complex.I ≠ 0 := smul_ne_zero hd.ne' Complex.I_ne_zero
  refine section_inversion K S h hc (a := a-π/2) hb hz ?_ ?_
  · rw [ha,axis]
    exact hi
  have he (s : ℝ) : s • z = (s*‖z‖) • point a :=
    (congrArg (fun y : ℂ => s • y) ha).trans (smul_smul _ _ _)
  rw [he,axis]
  exact ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
