module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Stretch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Change to the moving sampling center over the entire plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {t s u : ℝ} {x y q z : Point 2}

theorem moving_injective (t : ℝ) (hs : 0 ≤ s) (hu : u ∈ Icc (0:ℝ) 1) :
    Function.Injective (fun x => moving t s x u) := by
  intro x y h
  have hi := moving_distance t hs hu x y
  change moving t s x u = moving t s y u at h
  rw [h,sub_self,norm_zero,mul_zero] at hi
  by_contra hn
  exact hi.not_gt (mul_pos (mul_pos (exp_pos _) (J_pos hs x hu.1))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))

theorem moving_surjective (t : ℝ) (hs : 0 ≤ s) (hu : u ∈ Icc (0:ℝ) 1) :
    Function.Surjective (fun x => moving t s x u) := by
  intro y
  let x := (-(exp t)⁻¹) • y
  have hh : Continuous (fun r : ℝ => J s (r • x) u) := by
    have hd (r : ℝ) : 1+u*Q s (r • x) ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hu.1 (Q_nonneg hs _)))
    have hc : Continuous (fun r : ℝ => Q s (r • x)) := by
      simp only [Q,quadratic_smul]
      fun_prop
    unfold J D
    exact (continuous_const.add hc).div (continuous_const.add (continuous_const.mul hc)) hd
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc zero_le_one
    (hh.mul continuous_id').continuousOn
    (show 1 ∈ Icc (J s ((0:ℝ) • x) u * 0) (J s ((1:ℝ) • x) u * 1) by
      rw [mul_zero,mul_one]
      exact ⟨zero_le_one,one_le_J hs hu _⟩)
  refine ⟨r • x,?_⟩
  change J s (r • x) u * r = 1 at hr
  change moving t s (r • x) u = _
  rw [moving,smul_smul,neg_mul, mul_assoc,hr,mul_one]
  unfold x
  rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ (exp_pos _).ne',one_smul]

def original (t s u : ℝ) := Function.invFun (fun x => moving t s x u)

theorem original_moving (t : ℝ) (hs : 0 ≤ s) (hu : u ∈ Icc (0:ℝ) 1) (x : Point 2) :
    original t s u (moving t s x u) = x :=
  Function.leftInverse_invFun (moving_injective t hs hu) x

theorem moving_original (t : ℝ) (hs : 0 ≤ s) (hu : u ∈ Icc (0:ℝ) 1) (y : Point 2) :
    moving t s (original t s u y) u = y :=
  Function.rightInverse_invFun (moving_surjective t hs hu) y

theorem integral_moving (t : ℝ) (hs : 0 ≤ s) (hu : u ∈ Icc (0:ℝ) 1)
    (f : Point 2 → ℝ) :
    (∫ x, jacobian t s x u * f (moving t s x u)) = ∫ y, f y := by
  have he := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Point 2))
    MeasurableSet.univ (fun x _ => (moving_differentiable t hs hu.1 x).hasFDerivAt.hasFDerivWithinAt)
    (moving_injective t hs hu).injOn f
  simpa only [image_univ,(moving_surjective t hs hu).range_eq,Measure.restrict_univ,
    smul_eq_mul,abs_det_moving t hs hu] using he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
