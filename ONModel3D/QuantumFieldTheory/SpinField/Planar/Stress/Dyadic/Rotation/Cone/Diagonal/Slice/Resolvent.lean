module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Slice.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Diamond.Cayley
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Analysis.Normed.Ring.Units

/-! # The one-variable resolvent on the physical momentum strip -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open Filter
open scoped Topology

namespace Continuation

variable {c : Table} {w z : ℂ} {x p : ℝ} {N : ℕ}

open Complex

def character (z : ℂ) : ℂ := exp (-z * I)

def kernel (w : ℂ) : C(UnitInterval,ℂ) :=
  Ring.inverse (1 - w • monomial 1)

theorem character_diff : Differentiable ℂ character := by
  unfold character
  fun_prop

theorem character_norm (x : ℝ) : ‖character x‖ = 1 := by simp [character,norm_exp]

theorem wave_nat (n : ℕ) (x : ℝ) : wave n x = character x ^ n := by
  rw [character, ← Complex.exp_natCast_mul, wave]
  congr 1
  push_cast
  ring

theorem nonvanishing (hz : z ∈ Diamond.slit) (u : UnitInterval) :
    1 - character z * (u.val:ℂ) ≠ 0 := by
  let v := Diamond.phase z
  have hv : 0 < v.im := Diamond.phase_positive hz
  have h₁ : v^2 * character z = 1 := by
    rw [show v = exp (z/2*I) from rfl, character, sq, ← exp_add, ← exp_add,
      show z/2*I + z/2*I + -z*I = 0 by ring, exp_zero]
  intro he
  have h₂ : v^2 = (u.val:ℂ) := by
    calc
      _ = v^2 * 1 := (mul_one _).symm
      _ = _ := by rw [sub_eq_zero.mp he,← mul_assoc,h₁,one_mul]
  have hh := congrArg Complex.im h₂
  rw [sq,mul_im,ofReal_im] at hh
  have hzero : v.re = 0 :=
    (mul_eq_zero.mp (show v.re * v.im = 0 by linarith only [hh])).resolve_right hv.ne'
  have hr := congrArg Complex.re h₂
  rw [sq,mul_re,hzero,ofReal_re] at hr
  nlinarith only [hr,u.property.1,sq_pos_of_pos hv]

theorem kernel_diff (hz : z ∈ Diamond.slit) : DifferentiableAt ℂ kernel (character z) := by
  have hu : IsUnit (1 - character z • monomial 1) := by
    refine (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun u => ?_
    change 1 - character z * (u.val:ℂ)^1 ≠ 0
    rw [pow_one]
    exact nonvanishing hz u
  have hd : DifferentiableAt ℂ (fun w : ℂ => 1 - w • monomial 1) (character z) :=
    (differentiableAt_const _).sub (differentiableAt_id.smul_const (monomial 1))
  exact (differentiableAt_inverse hu).comp (f := fun w : ℂ => 1 - w • monomial 1)
    (character z) hd

theorem kernel_character (hz : z ∈ Diamond.slit) :
    DifferentiableAt ℂ (fun w => kernel (character w)) z :=
  (kernel_diff hz).comp z (character_diff z)

theorem norm_node : ‖monomial 1‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun u => ?_
  change ‖(u.val:ℂ)^1‖ ≤ 1
  rw [pow_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg u.property.1]
  exact u.property.2

theorem node_pow (w : ℂ) (n : ℕ) :
    (w • monomial 1)^n = w^n • monomial n := by
  ext u
  change (w * (u.val:ℂ)^1)^n = w^n * (u.val:ℂ)^n
  rw [pow_one,mul_pow]

theorem kernel_series (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ => w^n • monomial n) (kernel w) := by
  have h : ‖w • monomial 1‖ < 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) norm_node).trans_lt hw
  have he : kernel w = ∑' n : ℕ, (w • monomial 1)^n := NormedRing.inverse_one_sub _ h
  rw [he]
  exact (summable_geometric_of_norm_lt_one h).hasSum.congr_fun (fun n => (node_pow w n).symm)

end Continuation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
