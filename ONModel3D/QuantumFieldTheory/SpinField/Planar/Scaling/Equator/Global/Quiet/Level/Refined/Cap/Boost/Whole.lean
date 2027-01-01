module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On an intact concentric disk, the returning chart is a time
translation followed in operator order by the physical length scale
and the signed modular motion of the unit disk. -/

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

open UniqueCFT.Modular (unitary standard)
open Thermal.Dose.Transport.Physical (cones disk_standard)
open Twist.Fan (radius radius_mem radius_height rapidity)
open Real (sqrt arsinh)

private theorem parameter (hs : |σ| = 1) (hu : 0 < u) (hr : 0 < r) :
    log ((1 + -σ*radius u r)/(1 - -σ*radius u r)) = -σ*arsinh (r/u) := by
  rw [← rapidity hu hr]
  rcases le_total 0 σ with h|h
  · have he : σ = 1 := (abs_of_nonneg h).symm.trans hs
    rw [he,neg_one_mul,neg_one_mul,← sub_eq_add_neg,sub_neg_eq_add,← inv_div,Real.log_inv]
  have he : -σ = 1 := (abs_of_nonpos h).symm.trans hs
  rw [he,one_mul,one_mul]

variable (S : Space G T V) (h : Speed G T)

include S

theorem whole (hs : |σ| = 1) (hu : 0 < u) (hr : 0 < r) :
    chart h σ u * scaling h (log (radius u r)) =
      clock T (σ*sqrt (u^2+r^2)) * scaling h (log r) *
        unitary (standard (disk_standard h one_pos).1 (disk_standard h one_pos).2)
          (-σ*arsinh (r/u)) := by
  let p := radius u r
  let b := -σ*p
  have hp : 0 < p := (radius_mem hu hr).1
  have hb : |b| < 1 := by
    rw [show b = -σ*p from rfl,abs_mul,abs_neg,hs,one_mul,abs_of_pos hp]
    exact (radius_mem hu hr).2
  have hs₂ : b^2 = p^2 := by
    rw [show b = -σ*p from rfl,mul_pow,neg_sq,← sq_abs σ,hs,one_pow,one_mul]
  have hb₂ : 0 < 1-b^2 := by nlinarith only [(abs_lt.mp hb).1,(abs_lt.mp hb).2]
  have ht : σ*sqrt (u^2+r^2)+exp (log r)*b = σ*u := by
    have he : sqrt (u^2+r^2) = p*r+u := by
      rw [show p = (sqrt (u^2+r^2)-u)/r from rfl,div_mul_cancel₀ _ hr.ne',sub_add_cancel]
    rw [he,Real.exp_log hr,show b = -σ*p from rfl]
    ring
  have hd : log r + log (1-b^2) = log (2*u) + log p := by
    rw [← Real.log_mul hr.ne' hb₂.ne',← Real.log_mul (by positivity : 2*u ≠ 0) hp.ne',hs₂]
    exact congrArg log (radius_height hr).symm
  have h₁ := opposite_slide S h (-σ) (log p)
  rw [Real.exp_log hp,mul_comm p] at h₁
  have h₂ := disk_word S h hb
  rw [show log ((1+b)/(1-b)) = -σ*arsinh (r/u) from parameter hs hu hr] at h₂
  rw [chart,h₂]
  calc
    _ = clock T (σ*u) * (scaling h (log (2*u)) * scaling h (log p)) *
        turn (inversion h) (clock T b) := by
      simp only [mul_assoc]
      rw [h₁]
    _ = (clock T (σ*sqrt (u^2+r^2)) * clock T (exp (log r)*b)) *
        (scaling h (log r) * scaling h (log (1-b^2))) * turn (inversion h) (clock T b) := by
      rw [← (clock T).add,ht,← (scaling h).add,← (scaling h).add,hd]
    _ = _ := by
      simp only [mul_assoc]
      rw [← mul_assoc (scaling h (log r)) (clock T b),(cones h S).scale]
      simp only [mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
