module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation.Scale
import Mathlib.Tactic.Ring

/-! A ray is supported only in degree one. Convolving with the
posterior shifts its index by exactly one in both equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation

open Filter Finset Module Reference Reference.Action Reference.Action.Series MvPowerSeries
open Reference.Substitution (mon)
open Axis (pull line line_zero terms mem_terms term_pull monomial_line)
open scoped Classical Topology

variable {n m k : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]


open Critical Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (unitTest average)
open Letter.Packet.Field (Model)
open Letter
open LocalTest (Predicts weight_box)
open Axis (State Test Potential Law Kernel)
open Posterior (ray ray_zero ray_term single_apply)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)
    (T : Axis.Kernel v) (hT : ∀ x hx, Predicts (weight_box v.estimates x hx) cubes.box (T x))


theorem linear_ray {F : Type} [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (x : E) : linear L (ray x) = ray (L x) := by
  apply Series.ext
  intro d
  rw [← single_apply d,term_linear,ray_term,ray_term]
  split <;> simp

theorem lift_ray {F : Type} [AddCommGroup F] [Module ℝ F]
    (A : (Unit →₀ ℕ) → E →ₗ[ℝ] F) (x : E) (k : ℕ) :
    term (Finsupp.single () (k+1)) (lift A (ray x)) = A (Finsupp.single () k) x := by
  rw [lift_term,Posterior.diagonal,sum_eq_single_of_mem (k,1) (by simp)]
  · rw [ray_term,ite_eq_left rfl]
  rintro ⟨i,j⟩ hij hne
  have he : i+j = k+1 := mem_antidiagonal.mp hij
  have hj : j ≠ 1 := fun h => hne (Prod.ext (show i=k by omega) h)
  simp only [ray_term,ite_eq_right hj,map_zero]

include hT in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem ray_forward (x : Axis.State v) (k : ℕ) :
    term (Finsupp.single () (k+1)) (Axis.advance v T (ray x)) =
      v.U.C v.estimates (((k:ℝ)+1)⁻¹ • response v T x k
        (Meet.Restart.Layer.block v.fixed v.homogeneous (v.U.I v.fixed x))) := by
  rw [Axis.advance,Center.Test.motion,linear_ray,linear_ray,term_linear,lift_ray,
    integrated v T hT]
  rfl

include hT in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem first_forward (x : Axis.State v) :
    term (Finsupp.single () 1) (Axis.advance v T (ray x)) =
      v.U.reduced v.homogeneous v.estimates x := by
  rw [ray_forward v T hT x 0,response_zero v T hT,Nat.cast_zero,zero_add,inv_one,one_smul]
  rfl

theorem ray_backward (x : Axis.State v) (f : Dual ℝ (Axis.Test v)) (k : ℕ) :
    term (Finsupp.single () (k+1))
      (Axis.prior v T (ray x) (ray f + embed (average v.fixed))) =
      f.comp (response v T x k) + (average v.fixed).comp (response v T x (k+1)) := by
  rw [Axis.prior,linear_ray,map_add,map_add,lift_ray,lift_embed]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation
end
