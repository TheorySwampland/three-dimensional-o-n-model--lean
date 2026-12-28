module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Geometry

/-! # Moving the center of the conformal velocities

In lattice coordinates the pair is read at zero and `z`. Centering
the velocity at the latter point introduces the argument `w-z` at
the first. The minus signs in the two even-degree velocities restore
the usual translation signs in the local conformal algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Ward

open Coordinate QFTInfra.Foundation
open Tower (point point_axis)

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The two independent linear charge readings at a separated pair.
Their sum for a velocity centered at the second insertion vanishes. -/
def Balanced (A : Action E) (G : Space → Form E) : Prop :=
  ∀ z ≠ 0, ∀ x y, ∃ f g : (Point 2 → Point 2) →ₗ[ℝ] ℝ,
    (∀ v : Velocity, f v.field = G z (v.act A x) y) ∧
    (∀ v : Velocity, g v.field = G z x (v.act A y)) ∧
    (∀ v : Velocity, f (fun w => v.field (w-z.ofLp)) + g v.field = 0)

namespace Velocity

open scoped ContDiff

theorem shifted_smooth (v : Velocity) (p : Point 2) :
    ContDiff ℝ ∞ (fun w => v.field (w-p)) :=
  v.smooth.comp (contDiff_id.sub contDiff_const)

theorem shifted_killing (v : Velocity) (p : Point 2) :
    WardFlux.Single.Killing (fun w => v.field (w-p)) := by
  intro x
  have hj (i j) : WardFlux.jac (fun w => v.field (w-p)) x i j =
      WardFlux.jac v.field (x-p) i j := by
    unfold WardFlux.jac
    rw [fderiv_comp_sub (f := fun w => v.field w i)]
  obtain ⟨d,hd⟩ := v.killing (x-p)
  exact ⟨d,fun i j => by rw [hj,hj]; exact hd i j⟩

def center (z : Space) : (Point 2 → Point 2) →ₗ[ℝ] (Point 2 → Point 2) where
  toFun V w := V (w-z.ofLp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def displacement : Space →ₗ[ℝ] (Point 2 → Point 2) where
  toFun u _ := -point u
  map_add' u v := by ext; simp [add_comm]
  map_smul' t u := by ext; simp

def angular : Space →ₗ[ℝ] (Point 2 → Point 2) where
  toFun u w := point (axialCross (point.symm w) u)
  map_add' u v := by
    funext w
    simp [axialCross,WithLp.ofLp_add,WithLp.toLp_add]
  map_smul' t u := by
    funext w
    simp [axialCross,WithLp.ofLp_smul,WithLp.toLp_smul]

def special : Space →ₗ[ℝ] (Point 2 → Point 2) where
  toFun b w := -point (quadratic (point.symm w) b)
  map_add' b c := by
    funext w
    have he (u : Space) : quadratic u (b+c) = quadratic u b + quadratic u c := by
      unfold quadratic
      rw [inner_add_right]
      module
    simp only [he,map_add,neg_add,Pi.add_apply]
  map_smul' t b := by
    funext w
    have he (u : Space) : quadratic u (t • b) = t • quadratic u b := by
      unfold quadratic
      rw [real_inner_smul_right]
      module
    simp only [he,map_smul,RingHom.id_apply,Pi.smul_apply,smul_neg]

def rotations : Fin 3 → Velocity := ![M 1 2, M 2 0, M 0 1]

theorem displacement_basis (i : Fin 3) : displacement (basis i) = (P i).field := by
  funext w
  change -point (basis i) = _
  rw [point_axis,field]

theorem angular_basis (i : Fin 3) : angular (basis i) = (rotations i).field := by
  funext w
  change point (axialCross (point.symm w) (basis i)) = _
  have hw (j : Fin 3) : point.symm w j = w j := rfl
  funext j
  fin_cases i <;> fin_cases j <;> norm_num [rotations,rotation,Tower.point_apply,
    axialCross,cross_apply,hw,basis,PiLp.single_apply,QFTInfra.CFT.axis,Pi.single_apply]

theorem special_basis (i : Fin 3) : special (basis i) = (K i).field := by
  funext w
  have hr : ‖point.symm w‖ = radius w := by
    simp only [EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs]
    rfl
  have hi : ⟪point.symm w,basis i⟫_ℝ = w i := by
    rw [real_inner_comm,basis,EuclideanSpace.inner_single_left,map_one,one_mul]
    rfl
  change -point (quadratic (point.symm w) (basis i)) = _
  rw [quadratic,hi,hr,map_sub,map_smul,map_smul,point_axis,ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem inverse_sub (w : Point 2) (z : Space) :
    point.symm (w-z.ofLp) = point.symm w - z := by
  change point.symm (w-point z) = _
  rw [map_sub,ContinuousLinearEquiv.symm_apply_apply]

theorem center_displacement (z u : Space) :
    center z (displacement u) = displacement u := rfl

theorem center_dilation (z : Space) :
    center z D.field = D.field + displacement z := by
  funext w
  exact sub_eq_add_neg _ _

theorem center_angular (z u : Space) :
    center z (angular u) = angular u + displacement (axialCross z u) := by
  funext w
  change point (axialCross (point.symm (w-z.ofLp)) u) =
    point (axialCross (point.symm w) u) + -point (axialCross z u)
  rw [inverse_sub,sub_eq_add_neg,← neg_one_smul ℝ z,cross_add,cross_smul,
    neg_one_smul,map_add,map_neg]

theorem center_special (z b : Space) :
    center z (special b) = special b + (2*⟪z,b⟫_ℝ) • D.field +
      (2:ℝ) • angular (axialCross z b) + displacement (quadratic z b) := by
  funext w
  have he := quadratic_add (point.symm w) z b (-1)
  rw [neg_one_smul,← sub_eq_add_neg] at he
  change -point (quadratic (point.symm (w-z.ofLp)) b) =
    -point (quadratic (point.symm w) b) + (2*⟪z,b⟫_ℝ) • w +
    (2:ℝ) • point (axialCross (point.symm w) (axialCross z b)) +
    -point (quadratic z b)
  rw [inverse_sub,he]
  simp only [map_add,map_smul,ContinuousLinearEquiv.apply_symm_apply]
  module

end Velocity
end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
