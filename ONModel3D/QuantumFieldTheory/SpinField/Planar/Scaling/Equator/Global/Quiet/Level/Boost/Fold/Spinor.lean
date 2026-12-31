module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Word
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Real unimodular matrices act on symmetric forms with entries q, x and −v. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open UniqueCFT.Cap (rotate)

structure Spinor where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  det : a*d-b*c = 1

namespace Spinor

def apply (M : Spinor) (p : Point) : Point :=
  (M.a^2*p.1 + 2*M.a*M.b*p.2.1 - M.b^2*p.2.2,
   M.a*M.c*p.1 + (M.a*M.d+M.b*M.c)*p.2.1 - M.b*M.d*p.2.2,
   -M.c^2*p.1 - 2*M.c*M.d*p.2.1 + M.d^2*p.2.2)

instance : Mul Spinor where
  mul M N := ⟨M.a*N.a+M.b*N.c,M.a*N.b+M.b*N.d,M.c*N.a+M.d*N.c,M.c*N.b+M.d*N.d,by
    linear_combination (N.a*N.d-N.b*N.c)*M.det + N.det⟩

theorem prod_a (M N : Spinor) : (M*N).a = M.a*N.a+M.b*N.c := rfl
theorem prod_b (M N : Spinor) : (M*N).b = M.a*N.b+M.b*N.d := rfl
theorem prod_c (M N : Spinor) : (M*N).c = M.c*N.a+M.d*N.c := rfl
theorem prod_d (M N : Spinor) : (M*N).d = M.c*N.b+M.d*N.d := rfl

theorem apply_mul (M N : Spinor) (p : Point) :
    (M*N).apply p = M.apply (N.apply p) := by
  simp only [prod_a,prod_b,prod_c,prod_d,apply,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

def lean (r : ℝ) (hr : 0 < r) : Spinor :=
  ⟨(√r)⁻¹,0,0,√r,by simp [Real.sqrt_ne_zero'.mpr hr]⟩

theorem lean_apply (hr : 0 < r) (p : Point) : (lean r hr).apply p = boost r p := by
  simp [lean,apply,boost,inv_pow,Real.sq_sqrt hr.le,div_eq_inv_mul,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hr)]

def shift (h : ℝ) : Spinor := ⟨1,0,-h,1,by ring⟩

theorem shift_apply (h : ℝ) (p : Point) : (shift h).apply p = nullMove 0 h 0 p := by
  simp only [shift,apply,nullMove,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

def roll (t : ℝ) : Spinor :=
  ⟨cos t,-sin t,sin t,cos t,by linear_combination sin_sq_add_cos_sq t⟩

theorem roll_apply (t : ℝ) (p : Point) : (roll t).apply p = rotate (2*t) p := by
  rw [Rigid.Special.Axis.Dilation.rotate_apply,Real.cos_two_mul,Real.sin_two_mul]
  simp only [apply,roll,ofSpaceTime,Prod.mk.injEq]
  exact ⟨by linear_combination -p.2.2 * sin_sq_add_cos_sq t,by
    linear_combination -p.2.1 * sin_sq_add_cos_sq t,by
    linear_combination -p.1 * sin_sq_add_cos_sq t⟩

end Spinor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
