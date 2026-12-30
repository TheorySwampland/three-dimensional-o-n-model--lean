module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An orthogonal frame at the contact of two arcs. The handedness
distinguishes the two ends of an active semicircle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Matrix WithLp
open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)

def skew (x y : Space) : Space := toLp 2 (ofLp x ⨯₃ ofLp y)

theorem dot (x y : Space) : ⟪x,y⟫ = ofLp x ⬝ᵥ ofLp y := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]

theorem skew_sq (x y : Space) :
    ⟪skew x y,skew x y⟫ = ⟪x,x⟫ * ⟪y,y⟫ - ⟪x,y⟫^2 := by
  simp only [dot,skew,cross_dot_cross,dotProduct_comm (ofLp y) (ofLp x),sq]

theorem skew_twice (x y z : Space) :
    skew (skew x y) z = ⟪x,z⟫ • y - ⟪y,z⟫ • x := by
  simp only [dot,skew,ofLp_toLp,cross_cross_eq_smul_sub_smul,toLp_sub,toLp_smul,toLp_ofLp]

theorem continuous_skew : Continuous (fun p : Space × Space => skew p.1 p.2) := by
  unfold skew
  refine (PiLp.continuous_toLp 2 _).comp ?_
  simp only [cross_apply]
  apply continuous_pi
  intro i
  fin_cases i <;> simp only <;> fun_prop

structure Frame where
  base : Space
  normal : Space
  hand : ℝ
  bb : ⟪base,base⟫ = 1
  nn : ⟪normal,normal⟫ = 1
  bn : ⟪base,normal⟫ = 0
  hh : hand^2 = 1

namespace Frame

variable (f : Frame)

def tangent := f.hand • skew f.normal f.base

theorem nb : ⟪f.normal,f.base⟫ = 0 := by rw [real_inner_comm,f.bn]

theorem tt : ⟪f.tangent,f.tangent⟫ = 1 := by
  rw [tangent,real_inner_smul_left,real_inner_smul_right,skew_sq,f.nn,f.bb,f.nb]
  linarith only [f.hh]

theorem bt : ⟪f.base,f.tangent⟫ = 0 := by
  rw [tangent,real_inner_smul_right,dot,skew,ofLp_toLp,dot_cross_self,mul_zero]

theorem nt : ⟪f.normal,f.tangent⟫ = 0 := by
  rw [tangent,real_inner_smul_right,dot,skew,ofLp_toLp,dot_self_cross,mul_zero]

theorem tb : ⟪f.tangent,f.base⟫ = 0 := by rw [real_inner_comm,f.bt]

theorem tn : ⟪f.tangent,f.normal⟫ = 0 := by rw [real_inner_comm,f.nt]

theorem norm_base : ‖f.base‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← real_inner_self_eq_norm_sq,f.bb,one_pow]

theorem norm_normal : ‖f.normal‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← real_inner_self_eq_norm_sq,f.nn,one_pow]

theorem norm_tangent : ‖f.tangent‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← real_inner_self_eq_norm_sq,f.tt,one_pow]

theorem coordinates (y : Space) :
    ⟪f.base,y⟫^2 + ⟪f.normal,y⟫^2 + ⟪f.tangent,y⟫^2 = ⟪y,y⟫ := by
  have h := skew_sq (skew f.normal f.base) y
  rw [skew_twice,skew_sq,f.nn,f.bb,f.nb] at h
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    f.bb,f.bn,f.nb,f.nn] at h
  rw [tangent,real_inner_smul_left,mul_pow,f.hh]
  linarith only [h]

def point (b x z : ℝ) : Space := b • f.base + x • f.tangent + z • f.normal

theorem point_inner (b x z c y w : ℝ) :
    ⟪f.point b x z,f.point c y w⟫ = b*c + x*y + z*w := by
  simp only [point,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    f.bb,f.nn,f.tt,f.bt,f.tb,f.bn,f.nb,f.nt,f.tn]
  ring

end Frame
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end
