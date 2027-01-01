module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Probe
public import UniqueCFT.Geometry.Wedge.Boost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A fixed interval of boosts contains zero and log two. At the
initial rapidity the displacements of the two small disks differ by
a purely spatial translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike

open UniqueCFT.Geometry.Wedge (Point boost)
open UniqueCFT.Geometry.Pulse (plane position time)
open Rigid.Special.Axis.Dilation (core unit)
open Real (exp log)
open Set

variable {a t r : ℝ} {p : Point}

def window := Ioo (-(log 3)) (log 3)
def offset (t : ℝ) := (-5*t/3) • Complex.I
def bridge (t : ℝ) := (4*t/3) • Complex.I

theorem start : 0 ∈ window := by
  have h : 0 < log 3 := Real.log_pos (by norm_num)
  exact ⟨neg_lt_zero.mpr h,h⟩

theorem finish : log 2 ∈ window := by
  have h : 0 < log 2 := Real.log_pos (by norm_num)
  exact ⟨start.1.trans h,Real.log_lt_log two_pos (by norm_num)⟩

theorem range (ha : a ∈ window) :
    1/6 < exp (a-log 2) ∧ exp (a-log 2) < 6 := by
  have hl : 1/3 < exp a := by
    have h := Real.exp_lt_exp.mpr ha.1
    rwa [Real.exp_neg,Real.exp_log (by norm_num),← one_div] at h
  have hu : exp a < 3 := by
    have h := Real.exp_lt_exp.mpr ha.2
    rwa [Real.exp_log (by norm_num)] at h
  rw [Real.exp_sub,Real.exp_log two_pos]
  constructor <;> linarith only [hl,hu]

theorem lengths (hr : 0 < r) (h : r+|t| ≤ 1/64) :
    r+‖offset t‖ ≤ 1/32 ∧ 1/2+‖bridge t‖ ≤ 1 := by
  rw [offset,bridge,norm_smul,norm_smul,Complex.norm_I,mul_one,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,abs_mul,abs_mul,abs_neg,
    abs_of_pos (by norm_num : 0 < (5:ℝ)),abs_of_pos (by norm_num : 0 < (4:ℝ)),
    abs_of_pos (by norm_num : 0 < (3:ℝ))]
  constructor <;> linarith only [hr,h]

theorem coincidence (t : ℝ) :
    boost (exp (-log 2)) (t • unit - plane (offset t)) = plane (bridge t) := by
  rw [Real.exp_neg,Real.exp_log two_pos]
  ext <;> simp only [boost,Rigid.Special.Axis.Dilation.unit,plane,offset,bridge,Complex.smul_re,Complex.smul_im,
    Complex.I_re,Complex.I_im,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike
end
