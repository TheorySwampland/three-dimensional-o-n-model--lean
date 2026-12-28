module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Eigen
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Module

/-! # Changing the axis of a flux rotation inside a finite level

Conjugate a sine-cosine combination by the exponential of the
perpendicular generator. Its derivative vanishes by the two rotation
brackets. This uses the norm on one finite level only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Coordinate

open NormedSpace

section Rotation

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

theorem reverse_exp (X : R) : exp X * exp (-X) = 1 := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℝ R
  rw [← exp_add_of_commute (Commute.refl X).neg_right,add_neg_cancel,exp_zero]

theorem rotate_exp (D X Y : R) (hX : D*X-X*D = Y) (hY : D*Y-Y*D = -X) (s : ℝ) :
    exp (s • -D) * (Real.cos s • X + Real.sin s • Y) = X * exp (s • -D) := by
  let M (t : ℝ) := Real.cos t • X + Real.sin t • Y
  have hm (t : ℝ) : HasDerivAt M (D * M t - M t * D) t := by
    have he : D * M t - M t * D = (-Real.sin t) • X + Real.cos t • Y := by
      unfold M
      rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
        sub_eq_iff_eq_add.mp hX,sub_eq_iff_eq_add.mp hY]
      module
    rw [he]
    exact ((Real.hasDerivAt_cos t).smul_const X).add ((Real.hasDerivAt_sin t).smul_const Y)
  let f (t : ℝ) := exp (t • -D) * M t * exp (t • D)
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have hd := ((hasDerivAt_exp_smul_const (-D) t).mul (hm t)).mul
      (hasDerivAt_exp_smul_const' D t)
    convert hd using 1
    simp only [Pi.mul_apply,mul_assoc,mul_sub,sub_mul,add_mul,mul_neg,neg_mul]
    abel
  have he := is_const_of_deriv_eq_zero (f := f)
    (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) s 0
  have hb : f 0 = X := by simp [f,M]
  rw [hb] at he
  conv_rhs => lhs; rw [← he]
  change exp (s • -D) * M s = exp (s • -D) * M s * exp (s • D) * exp (s • -D)
  rw [mul_assoc _ (exp (s • D)),smul_neg,reverse_exp,mul_one]

theorem rotate_pair (D X Y : R) (hX : D*X-X*D = Y) (hY : D*Y-Y*D = -X) (s : ℝ) :
    ∃ M N : R, M*N = 1 ∧ N*M = 1 ∧
      M * (Real.cos s • X + Real.sin s • Y) = X * M :=
  ⟨_,exp (-(s • -D)),reverse_exp (s • -D),
    by simpa only [neg_neg] using reverse_exp (-(s • -D)),rotate_exp D X Y hX hY s⟩

end Rotation

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {B : Form E} {V : Submodule ℝ E}

def Carries (V : Submodule ℝ E) (X Y : Module.End ℝ E) : Prop :=
  ∃ e : E ≃ₗ[ℝ] E, ∀ x ∈ V, e x ∈ V ∧ e (X x) = Y (e x)

theorem Carries.trans {X Y Z : Module.End ℝ E} (h : Carries V X Y) (k : Carries V Y Z) :
    Carries V X Z := by
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd⟩ := k
  refine ⟨e.trans d,fun x hx => ⟨(hd _ (he _ hx).1).1,?_⟩⟩
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,(he _ hx).2,(hd _ (he _ hx).1).2]

theorem rotate_axis (hb : Grading.Positive B) [FiniteDimensional ℝ V]
    {D X Y : Module.End ℝ E}
    (hd : ∀ x ∈ V, D x ∈ V) (hx : ∀ x ∈ V, X x ∈ V) (hy : ∀ x ∈ V, Y x ∈ V)
    (hX : ∀ x, D (X x) - X (D x) = Y x) (hY : ∀ x, D (Y x) - Y (D x) = -X x)
    (s : ℝ) : Carries V (Real.cos s • X + Real.sin s • Y) X := by
  let h := hb.restrict V
  let _ : InnerProductSpace.Core ℝ V := h.core
  let _ : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore h.core.toCore
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let d : V →L[ℝ] V := (D.restrict hd).toContinuousLinearMap
  let u : V →L[ℝ] V := (X.restrict hx).toContinuousLinearMap
  let v : V →L[ℝ] V := (Y.restrict hy).toContinuousLinearMap
  have h₁ : d*u - u*d = v := by ext1 x; exact Subtype.ext (hX x)
  have h₂ : d*v - v*d = -u := by ext1 x; exact Subtype.ext (hY x)
  obtain ⟨M,N,hMN,hNM,hrot⟩ := rotate_pair d u v h₁ h₂ s
  have hinj : Function.LeftInverse N M := fun x => DFunLike.congr_fun hNM x
  have hsurj : Function.RightInverse N M := fun x => DFunLike.congr_fun hMN x
  let e := LinearEquiv.ofBijective M.toLinearMap ⟨hinj.injective,hsurj.surjective⟩
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨g, fun x hmem => ?_⟩
  let w : V := ⟨x,hmem⟩
  have hw : (e w : E) = g x := hg w
  have hp := DFunLike.congr_fun hrot w
  have ht : (e ((Real.cos s • u + Real.sin s • v) w) : E) = X (e w) :=
    congrArg Subtype.val hp
  rw [hg,hw] at ht
  exact ⟨hw ▸ (e w).property,ht⟩

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
