module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Field
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The Jacobian of a conformal velocity

A conformal velocity is a quadratic polynomial. Its derivative is the
sum of a dilation and a rotation at each point, so the symmetric part
of the Jacobian is scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open QFTInfra.CFT QFTInfra.Foundation Matrix
open Stress.WardFlux (jac)
open Stress.WardFlux.Single (Killing)
open scoped ContDiff

variable (g : Generator 2) (u w : Point 2)

theorem radius_square {d : ℕ} (u : Point d) : radius u ^ 2 = u ⬝ᵥ u := by
  unfold radius
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [dotProduct, sq]

theorem dilation_smooth : ContDiff ℝ ∞ g.dilation := by
  unfold Generator.dilation dotProduct
  fun_prop

theorem velocity_smooth : ContDiff ℝ ∞ g.velocity := by
  refine contDiff_pi.mpr fun i => ?_
  simp only [Generator.velocity, radius_square, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  fun_prop

theorem rotation_skew : (g.rotation u).transpose = -g.rotation u := by
  simp only [Generator.rotation, transpose_add, g.hR, transpose_smul, transpose_sub,
    transpose_vecMulVec, neg_add, ← smul_neg, neg_sub]

/-- Along an affine line the velocity is an exact quadratic polynomial. -/
theorem velocity_line (t : ℝ) :
    g.velocity (u + t • w) =
      g.velocity u + t • (g.dilation u • w + (g.rotation u).mulVec w) +
        t ^ 2 • ((2 * (g.c ⬝ᵥ w)) • w - (radius w ^ 2) • g.c) := by
  funext i
  simp only [Generator.velocity, Generator.dilation, Generator.rotation, radius_square,
    mulVec_add, mulVec_smul, add_mulVec, smul_mulVec, sub_mulVec, vecMulVec_mulVec,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_comm w u,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  ring

theorem derivative_velocity :
    fderiv ℝ g.velocity u w = g.dilation u • w + (g.rotation u).mulVec w := by
  have ht := hasDerivAt_id' (0 : ℝ)
  have hline : HasDerivAt (fun t : ℝ => u + t • w) w 0 := by
    simpa only [one_smul] using (ht.smul_const w).const_add u
  have hd := ((velocity_smooth g).differentiable (by simp) (u + (0 : ℝ) • w)).hasFDerivAt
  have h := hd.comp_hasDerivAt 0 hline
  rw [zero_smul, add_zero] at h
  apply h.unique
  simp only [Function.comp_def, velocity_line]
  exact (((ht.smul_const _).const_add _).add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const _)).congr_deriv (by norm_num)

theorem velocity_jac (a b : Fin 3) :
    jac g.velocity u a b = (if a = b then g.dilation u else 0) + g.rotation u a b := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) a (g.velocity u)).comp u
    ((velocity_smooth g).differentiable (by simp) u).hasFDerivAt
  rw [jac, show (fun x => g.velocity x a) = (fun x : Point 2 => x a) ∘ g.velocity from rfl,
    h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    derivative_velocity, axis, mulVec_single_one]
  simp [Pi.single_apply]

theorem rotation_swap (a b : Fin 3) : g.rotation u b a = -g.rotation u a b :=
  congrFun (congrFun (rotation_skew g u) a) b

/-- A conformal velocity satisfies the conformal Killing equation. -/
theorem velocity_killing : Killing g.velocity := by
  intro x
  refine ⟨2 * g.dilation x, fun a b => ?_⟩
  rw [velocity_jac, velocity_jac, rotation_swap g x a b]
  by_cases h : a = b
  · simp only [h, ite_true]
    ring
  · simp only [h, Ne.symm h, ite_false]
    ring

theorem velocity_trace : ∑ b, jac g.velocity u b b = 3 * g.dilation u := by
  have h (b : Fin 3) : g.rotation u b b = 0 := by linarith only [rotation_swap g u b b]
  simp only [velocity_jac, h, ite_true, add_zero, Fin.sum_univ_three]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
