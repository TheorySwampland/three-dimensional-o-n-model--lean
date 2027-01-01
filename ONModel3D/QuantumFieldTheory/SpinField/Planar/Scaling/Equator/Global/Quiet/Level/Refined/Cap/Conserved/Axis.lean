module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! A spin-one vector fixed by rotations in the transverse plane changes sign under a perpendicular half turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved

open StressTensor.Unitarity Real
open Stress.Visible.Spin (Turn)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {v : E}

theorem casimir_X (u : E) : A.C (A.X u) = A.X (A.C u) := by
  have h₁ (x : E) : A.Y (A.X x) = A.X (A.Y x) - A.Z x := by rw [← A.XY x]; abel
  have h₂ (x : E) : A.Z (A.X x) = A.Y x + A.X (A.Z x) :=
    sub_eq_iff_eq_add.mp (A.ZX x)
  rw [Angular.C,Angular.C,map_sub,map_sub,map_neg,h₁ u,h₂ u,map_sub,map_add,
    h₁ (A.Y u),h₂ (A.Z u)]
  abel

theorem axial_square (hc : A.C v = (2:ℝ) • v) (hz : A.Z v = 0) :
    A.X (A.X v) = -v := by
  have h₁ := A.ZX v
  have h₂ := A.YZ v
  rw [hz,map_zero,sub_zero] at h₁
  rw [hz,map_zero,zero_sub] at h₂
  have he := A.skewZ (A.X v) (A.Y v)
  rw [h₁,← inner_neg_right,h₂,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  have h := A.C_inner v
  rw [hc,real_inner_smul_left,real_inner_self_eq_norm_sq,hz,norm_zero] at h
  have hi := A.C_inner (A.X v)
  rw [casimir_X,hc,map_smul,real_inner_smul_left,real_inner_self_eq_norm_sq,h₁] at hi
  apply eq_neg_of_add_eq_zero_left
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [norm_add_sq_real,A.skewX,real_inner_self_eq_norm_sq]
  linarith only [h,he,hi,sq_nonneg ‖A.Y (A.X v)‖]

theorem fixed_zero {J : E →ₗ[ℝ] E} (R : Turn J) (hs : J (J v) = -v)
    (hf : R.move π v = v) : v = 0 := by
  let f := fun t => ⟪v,R.move t v⟫
  let g := fun t => ⟪v,R.move t (J v)⟫
  have h₁ (t) : HasDerivAt f (g t) t := by
    simpa only [f,g,R.commute,inner_zero_left,add_zero] using
      (hasDerivAt_const t v).inner ℝ (R.deriv t v)
  have h₂ (t) : HasDerivAt g (-f t) t := by
    simpa only [f,g,← R.commute,hs,map_neg,inner_neg_right,inner_zero_left,add_zero] using
      (hasDerivAt_const t v).inner ℝ (R.deriv t (J v))
  let p := fun t => f t * cos t - g t * sin t
  have hp (t) : HasDerivAt p 0 t := by
    convert ((h₁ t).mul (hasDerivAt_cos t)).sub ((h₂ t).mul (hasDerivAt_sin t)) using 1
    ring
  have ht := is_const_of_deriv_eq_zero (f := p) (fun t => (hp t).differentiableAt)
    (fun t => (hp t).deriv) π 0
  simp only [p,f,hf,R.zero,cos_pi,sin_pi,cos_zero,sin_zero,mul_one,mul_neg,
    mul_zero,sub_zero] at ht
  exact inner_self_eq_zero.mp (by linarith only [ht] : ⟪v,v⟫ = 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved
end
