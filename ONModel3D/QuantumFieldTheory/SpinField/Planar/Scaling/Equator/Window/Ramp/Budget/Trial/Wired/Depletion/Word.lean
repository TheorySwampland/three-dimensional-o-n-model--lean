module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Environment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Front

/-! Absorb initial radii into the couplings on each individual
spatial word. The external factors remain unchanged even for
a path tested before its first use of the field endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion

open NonGaussian.Bridge NonGaussian.Bridge.Chain NonGaussian.Bridge.Chain.Signed
open Thermal.Length.Weak (reach priorMark)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : NonGaussian.Bridge.Graph I E) {q : I → ℝ}

theorem word (hq : 0 ≤ q) (a b : I) (w : List I) :
    ordinary g q a b w = ENNReal.ofReal (Real.sqrt (q a) * Real.sqrt (q b)) *
      ordinary (environment g q) 1 a b w := by
  have hv : Z (environment g q) = fun r => Z g (q*r) := by
    funext r
    unfold Z
    rw [environment_vacuum g hq]
  have hv' : Z (environment g q) 1 = Z g q := by simp only [hv,mul_one]
  apply (ENNReal.mul_right_inj (Z_pos g q).ne' (Z_top g q)).mp
  rw [← bare_vacuum,mul_left_comm,← hv',← bare_vacuum]
  have he := integrate_scale hq w (Z g) 1
  rw [mul_one,← hv] at he
  rw [he]
  cases w with
  | nil => simp [bare]
  | cons i w =>
    rw [bare,bare]
    split
    · next h =>
      rw [← mul_assoc,rate_scale g hq,h.2,h.1,mul_assoc]
    simp

theorem reach_scale (hq : 0 ≤ q) (a b : I) (A : I → Prop) :
    (reach g q a b A).toReal = Real.sqrt (q a) * Real.sqrt (q b) *
      (reach (environment g q) 1 a b A).toReal := by
  have h : reach g q a b A = ENNReal.ofReal (Real.sqrt (q a) * Real.sqrt (q b)) *
      reach (environment g q) 1 a b A := by
    unfold reach tested
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun w => by rw [word g hq,mul_left_comm]
  rw [h,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]

omit [DecidableEq I] in
theorem response_scale (q : I → ℝ) (a b : I) :
    response g q a b = Real.sqrt (q a) * Real.sqrt (q b) * response (environment g q) 1 a b := by
  rw [response,response_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion
