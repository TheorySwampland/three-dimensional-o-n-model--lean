module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Angle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A half turn reverses a perpendicular rotation generator. This
converts the even diagonal contrast to a shear without selecting a
basis in the primary space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin

open StressTensor.Unitarity Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Turn

variable {J U V : E →ₗ[ℝ] E} (R : Turn J)

private theorem derivative_pair (hJ : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫)
    (hU : ∀ x, ‖U x‖ ≤ 3 * ‖x‖) (h : ∀ x, U (J x) - J (U x) = V x)
    (u v : E) (t : ℝ) :
    HasDerivAt (fun s => ⟪U (R.move s u), R.move s v⟫) ⟪V (R.move t u), R.move t v⟫ t := by
  let F := U.mkContinuous 3 hU
  have hd : HasDerivAt (fun s => U (R.move s u)) (U (J (R.move t u))) t :=
    F.hasFDerivAt.comp_hasDerivAt t (R.deriv t u)
  rw [← h, inner_sub_left, hJ, sub_neg_eq_add, add_comm]
  exact hd.inner ℝ (R.deriv t v)

/-- The adjoint action on a perpendicular generator at angle π. -/
theorem reverse (hJ : ∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫)
    (hU : ∀ x, ‖U x‖ ≤ 3 * ‖x‖) (hV : ∀ x, ‖V x‖ ≤ 3 * ‖x‖)
    (hu : ∀ x, U (J x) - J (U x) = V x) (hv : ∀ x, V (J x) - J (V x) = -U x)
    {u : E} (he : R.move π u = u) : R.move π (U u) = -U u := by
  let f := fun t => ⟪U (R.move t u), R.move t (U u)⟫
  let g := fun t => ⟪V (R.move t u), R.move t (U u)⟫
  have hf (t : ℝ) : HasDerivAt f (g t) t := R.derivative_pair hJ hU hu u (U u) t
  have hg (t : ℝ) : HasDerivAt g (-f t) t := by
    have hd := R.derivative_pair (V := -U) hJ hV hv u (U u) t
    simpa only [LinearMap.neg_apply, inner_neg_left] using hd
  let k := fun t => f t * cos t - g t * sin t
  have hk (t) : HasDerivAt k 0 t := by
    convert ((hf t).mul (hasDerivAt_cos t)).sub ((hg t).mul (hasDerivAt_sin t)) using 1
    ring
  have hc := is_const_of_deriv_eq_zero (f := k) (fun t => (hk t).differentiableAt)
    (fun t => (hk t).deriv) π 0
  simp only [k, f, R.zero, he, cos_zero, sin_zero, cos_pi, sin_pi, mul_one, mul_neg,
    mul_zero, sub_zero, real_inner_self_eq_norm_sq] at hc
  apply eq_neg_of_add_eq_zero_left
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_add_sq_real, R.norm, real_inner_comm]
  linarith only [hc]

end Turn

variable {A : Angular E} {d : ℝ}

theorem bounded (hp : A.Positive d) (hd : d ≤ 3) (x : E) :
    ‖A.X x‖ ≤ 3 * ‖x‖ ∧ ‖A.Y x‖ ≤ 3 * ‖x‖ ∧ ‖A.Z x‖ ≤ 3 * ‖x‖ := by
  have hc := A.casimir_le hp hd x
  rw [Angular.C_inner] at hc
  refine ⟨?_, ?_, ?_⟩ <;> apply le_of_sq_le_sq _ (by positivity) <;>
    linarith only [hc, sq_nonneg ‖x‖, sq_nonneg ‖A.X x‖, sq_nonneg ‖A.Y x‖, sq_nonneg ‖A.Z x‖]

theorem reverseY (Y : Turn A.Y) (hp : A.Positive d) (hd : d ≤ 3) {u : E}
    (he : Y.move π u = u) : Y.move π (A.X u) = -A.X u :=
  Y.reverse A.skewY (fun x => (bounded hp hd x).1) (fun x => (bounded hp hd x).2.2)
    A.XY (fun x => by rw [← A.YZ, neg_sub]) he

theorem reverseZ (Z : Turn A.Z) (hp : A.Positive d) (hd : d ≤ 3) {u : E}
    (he : Z.move π u = u) : Z.move π (A.X u) = -A.X u := by
  apply Z.reverse (V := -A.Y) A.skewZ (fun x => (bounded hp hd x).1) _ _ _ he
  · intro x
    rw [LinearMap.neg_apply, norm_neg]
    exact (bounded hp hd x).2.1
  · intro x
    rw [LinearMap.neg_apply, ← A.ZX, neg_sub]
  · intro x
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, ← A.YZ, neg_sub_neg, neg_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin
end
