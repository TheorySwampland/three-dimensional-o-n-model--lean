module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Axis
import Mathlib.Tactic.Linarith

/-! Both main disks use the opposite chart sign. Removing the collar gives the signed rapidities at the two physical radii, so their difference is precisely the logarithmic window increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient

open Set Real
open Twist.Sheet (orientation)
variable {k n : ℕ} {t d σ y R : ℝ}

def length (b : Bool) : ℝ := if b then 2 else 1

def elapsed (σ y R : ℝ) := -(σ * arsinh (R/y))

def target (a : ℝ → ℂ) (σ y d : ℝ) (b : Bool) :=
  (length b)^d • a (elapsed σ y (length b))

theorem elapsed_eq (t R : ℝ) :
    elapsed (-orientation t) |t|⁻¹ R = arsinh (R*t) := by
  rw [elapsed,div_inv_eq_mul,orientation]
  split
  next ht => rw [abs_of_nonneg ht,neg_one_mul,neg_neg]
  next ht =>
    rw [abs_of_neg (lt_of_not_ge ht),neg_neg,one_mul,mul_neg,arsinh_neg,neg_neg]

theorem target_change (a : ℝ → ℂ) (t d : ℝ) :
    target a (-orientation t) |t|⁻¹ d true - target a (-orientation t) |t|⁻¹ d false =
      Twist.change a d t := by
  rw [target,target,elapsed_eq,elapsed_eq,Twist.change]
  simp only [length,ite_true,Bool.false_eq_true,ite_false,Real.one_rpow,one_smul,one_mul]

theorem length_mem (b : Bool) : length b ∈ Ioc (0:ℝ) 2 := by
  cases b <;> norm_num [length]

theorem radial_size (y : ℝ) (b : Bool) :
    Twist.Fan.radius y (length b) = Twist.Assembly.radius y b := by
  cases b <;> rfl

theorem size_limit (hy : 0 < y) (h : y ≤ 1/8) (b : Bool) :
    Twist.Assembly.radius y b ≤ 1-y/4 := by
  obtain ⟨_,h₁,h₂⟩ := Twist.Fan.radius_gap hy h
  cases b
  · change Twist.Fan.radius y 1 ≤ _
    linarith only [hy,h₁,h₂]
  exact h₂

theorem height_limit (hk : 0 < k) (hw : Twist.Fan.width k 0 ≤ 1)
    (h : Twist.Fan.Height k n (1/16) y) : y ≤ 1/8 := by
  linarith only [h.high,(Twist.Fan.narrower hk n).trans hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
