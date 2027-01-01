module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact factorization on both null axes. The residual fractional
linear motion preserves the real unit interval, and the two sheets
carry opposite rapidities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sheet

open Real Set Metric
open scoped ComplexConjugate

variable {u w σ L r : ℝ} {z e : ℂ} {p : ℝ × ℂ}

open Fan (radius radius_mem radius_height rapidity)

variable {s t : ℝ}

def orientation (s : ℝ) := if 0 ≤ s then (1:ℝ) else -1

theorem orientation_abs (s : ℝ) : |orientation s| = 1 := by
  unfold orientation
  split <;> norm_num

theorem axis_parameter (hs : 0 < |s|) (hr : 0 < r) :
    let b := orientation s * radius |s|⁻¹ r
    log ((1+b)/(1-b)) = arsinh (r*s) := by
  have h := rapidity (inv_pos.mpr hs) hr
  rw [div_inv_eq_mul] at h
  dsimp only [orientation]
  split
  next h₀ =>
    rw [one_mul]
    rw [abs_of_nonneg h₀] at h ⊢
    exact h
  next h₀ =>
    have ht : s < 0 := lt_of_not_ge h₀
    rw [neg_one_mul,← sub_eq_add_neg,sub_neg_eq_add,← inv_div,log_inv,h,abs_of_neg ht,
      mul_neg,arsinh_neg,neg_neg]

theorem ray_denominator (hσ : |σ| = 1) (hu : 0 < u) (hr : 0 < r) (ht : |t| ≤ 1) :
    0 < 1-σ*radius u r*t := by
  have h := radius_mem hu hr
  refine sub_pos.mpr ((le_abs_self _).trans_lt ?_)
  rw [abs_mul,abs_mul,hσ,one_mul,abs_of_pos h.1]
  exact (mul_le_of_le_one_right h.1.le ht).trans_lt h.2

theorem axis (hσ : |σ| = 1) (hu : 0 < u) (hr : 0 < r) (ht : |t| ≤ 1) :
    let p := radius u r
    σ*u*((1+σ*p*t)/(1-σ*p*t)) =
      σ*sqrt (u^2+r^2) + r*((t-σ*p)/(1-σ*p*t)) := by
  have he : sqrt (u^2+r^2) = u + r*radius u r := by
    rw [radius,mul_div_cancel₀ _ hr.ne',← add_sub_assoc,add_sub_cancel_left]
  have hv : σ * σ = 1 := by rw [← sq,← sq_abs,hσ,one_pow]
  have hh := radius_height (u := u) hr
  have hd := ray_denominator hσ hu hr ht
  dsimp only
  rw [he]
  field_simp
  linarith only [congrArg (fun x : ℝ => x * t) hh,
    congrArg (fun x : ℝ => x * u * radius u r * t) hv,
    congrArg (fun x : ℝ => x * r * radius u r ^ 2 * t) hv]

theorem circle (σ : ℝ) (hu : 0 < u) (hr : 0 < r) (he : ‖e‖ = 1) :
    inverse σ u (radius u r • e) = (σ*sqrt (u^2+r^2),r • e) := by
  obtain ⟨h₁,h₂⟩ := Fan.radial hu hr
  rw [inverse,norm_smul,Real.norm_of_nonneg (radius_mem hu hr).1.le,he,mul_one,h₂,smul_smul,
    div_mul_eq_mul_div,h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sheet
end
