module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Special
public import Mathlib.Tactic.DeriveFintype

/-! # A finite set of physical velocities for the flux algebra

A displacement in the two-point reading moves the second lattice site.
With the first site as the active insertion, translations and special
conformal transformations therefore carry the opposite coordinate sign.
The linear velocities keep the usual sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

open QFTInfra.Foundation WardFlux Matrix
open scoped ContDiff

namespace Ward

inductive Velocity
  | P (i : Fin 3)
  | D
  | M (i j : Fin 3)
  | K (i : Fin 3)
  deriving DecidableEq, Fintype

namespace Velocity

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def field : Velocity → Point 2 → Point 2
  | P i => fun _ => -QFTInfra.CFT.axis i
  | D => id
  | M i j => rotateField j i
  | K i => fun z => -specialField z i

def degree : Velocity → ℕ
  | P _ => 0
  | D | M _ _ => 1
  | K _ => 2

def act (v : Velocity) (A : Action E) : Module.End ℝ E :=
  match v with
  | P i => A.P i
  | D => A.D
  | M i j => A.M i j
  | K i => A.K i

theorem rotation (i j : Fin 3) (z : Point 2) :
    (M i j).field z = z j • QFTInfra.CFT.axis i - z i • QFTInfra.CFT.axis j := by
  rw [field,rotateField,Motion.J_apply,neg_sub]

theorem smooth (v : Velocity) : ContDiff ℝ ∞ v.field := by
  cases v with
  | P => exact contDiff_const
  | D => exact contDiff_id
  | M i j => exact rotate_smooth j i
  | K i => exact (special_smooth i).neg

theorem killing (v : Velocity) : WardFlux.Single.Killing v.field := by
  cases v with
  | P => exact WardFlux.Single.Killing.constant _
  | D => exact WardFlux.Single.Killing.dilation
  | M i j => exact WardFlux.Single.Killing.rotate j i
  | K i =>
    intro z
    obtain ⟨d,hd⟩ := WardFlux.Single.Killing.special i z
    refine ⟨-d,fun a b => ?_⟩
    have he (a b : Fin 3) : jac (K i).field z a b =
        -jac (fun w => specialField w i) z a b := by
      simp only [field,jac,Pi.neg_apply,fderiv_fun_neg,neg_apply]
    rw [he,he,← neg_add,hd]
    split <;> simp

theorem homogeneous (v : Velocity) (t : ℝ) (z : Point 2) :
    v.field (t • z) = t^v.degree • v.field z := by
  cases v with
  | P => simp [field,degree]
  | D => simp [field,degree]
  | M i j =>
    rw [rotation,rotation,degree,pow_one]
    simp only [Pi.smul_apply,smul_eq_mul,smul_sub,smul_smul]
  | K i =>
    have hr : radius (t • z)^2 = t^2 * radius z^2 := by
      rw [Geometry.radius_sq,Geometry.radius_sq,smul_dotProduct,dotProduct_smul,
        smul_eq_mul,smul_eq_mul]
      ring
    simp only [field,degree,specialField,Pi.smul_apply,smul_eq_mul,hr]
    module

end Velocity
end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
