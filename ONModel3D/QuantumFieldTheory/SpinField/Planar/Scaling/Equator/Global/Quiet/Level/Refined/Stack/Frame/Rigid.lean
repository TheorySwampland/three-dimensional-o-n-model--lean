module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The affine equation on the plane uniquely determines the rotated pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Metric Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)
open scoped RealInnerProductSpace

variable {o a b c r t m j E θ R χ ε : ℝ} {g : Chart} {z w k : ℂ}

theorem span_lifts {n : Space} {d : ℝ} (ho : 0 < o)
    (h : ∀ z, ⟪n,lift o z⟫ = d) : n = 0 := by
  have hh (z : ℂ) : ⟪n,stereo z⟫ = d := by
    have hx := h (o⁻¹ • z)
    rwa [lift,smul_inv_smul₀ ho.ne'] at hx
  have hx : n 0 = d := by simpa [stereo_inner] using hh 0
  have hy : n 1 = d := by
    have hi := hh 2
    rw [stereo_inner,Complex.sq_norm,Complex.normSq_apply] at hi
    norm_num at hi
    linarith only [hi]
  have hz : n 1 = -d := by
    have hi := hh (-2)
    rw [stereo_inner,Complex.sq_norm,Complex.normSq_apply] at hi
    norm_num at hi
    linarith only [hi]
  have hw := hh (2*Complex.I)
  rw [stereo_inner,Complex.sq_norm,Complex.normSq_apply] at hw
  norm_num [Complex.mul_re,Complex.mul_im] at hw
  apply space_ext <;> simp only [PiLp.zero_apply] <;> linarith only [hx,hy,hz,hw]

theorem identify {Q : Rigid} {l : ℝ} (ho : 0 < o) (hn : ‖normal g r‖ = 1)
    (he : ∀ z, l * value a t m j (Q (lift o z)) = residual o g r b z) :
    Q (hub o g r b) = l • triple t (-m) 1 := by
  apply sub_eq_zero.mp
  apply Q.symm.injective
  rw [map_zero]
  apply span_lifts (d := level o g r b - l*(t*√(1-a^2)-m*j)) ho
  intro z
  rw [← Q.inner_map_map,Q.apply_symm_apply,inner_sub_left,Q.inner_map_map,real_inner_smul_left]
  have hx : ⟪triple t (-m) 1,Q (lift o z)⟫ = t*Q (lift o z) 0-m*Q (lift o z) 1+Q (lift o z) 2 := by
    rw [dot,Matrix.vec3_dotProduct]
    change t*_ + (-m)*_ + 1*_ = _
    ring
  have hs := equation o (axis g r b) z (size g r b)
  rw [gap hn,dist_eq_norm] at hs
  have hu := he z
  rw [value,residual] at hu
  rw [hx,hub,level]
  linarith only [hs,hu]

theorem factor_bound {l : ℝ} {Q : Rigid} (ho : 0 < o) (hR : 0 < R)
    (ha : a ∈ Ioc (0:ℝ) (1/10^6)) (hz : z ∈ sphere k R)
    (hp : Q (lift o z) = place a)
    (hn : Q (pole o k R) = l • triple t (-m) 1) :
    l ≤ 2*(o*R) := by
  have hx := skew_sq (Q (pole o k R)) (Q (lift o z))
  have hu : ⟪lift o z,lift o z⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,lift,stereo_unit,one_pow]
  rw [Q.inner_map_map,Q.inner_map_map,Q.inner_map_map,pole_length,hu,on_circle o hz] at hx
  rw [hn,hp,real_inner_self_eq_norm_sq] at hx
  have hi := pow_le_pow_left₀ (abs_nonneg _)
    (component (skew (l • triple t (-m) 1) (place a)) 1) 2
  have ht : a^2 ≤ (1/10^6:ℝ)^2 := pow_le_pow_left₀ ha.1.le ha.2 _
  rw [skew_one,place,PiLp.smul_apply,PiLp.smul_apply,triple_zero,triple_two,triple_zero,triple_two,
    smul_eq_mul,smul_eq_mul,mul_one,mul_zero,sub_zero,sq_abs,mul_pow,
    Real.sq_sqrt (by linarith only [ht])] at hi
  unfold place at hx
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hi,hx,mul_le_mul_of_nonneg_left ht (sq_nonneg l),sq_nonneg l]

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
