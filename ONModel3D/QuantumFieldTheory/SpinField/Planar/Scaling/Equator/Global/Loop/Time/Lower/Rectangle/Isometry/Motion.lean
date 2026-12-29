module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Whole.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Pair

/-! An involutive lattice symmetry acts row by row on the whole-plane ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry.Flip

open Filter MeasureTheory StatisticalMechanics
open Recovery.Plane.Cone.Ray (Ambient smooth)
open Light.Plane (family step step_norm vacuum wholePower)
open Light.Ultra
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (f : Flip)
    (hν : IsFreeBoundaryState betaChi ν)

theorem row_bound :
    ‖(f.unitary hν).toLinearIsometry.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact ((f.unitary hν).norm_map x).le

def rows : operators (family ν) :=
  ⟨fun _ => (f.unitary hν).toLinearIsometry.toContinuousLinearMap, 1, fun _ => f.row_bound hν⟩

def ride (ξ : sections (family ν)) : sections (family ν) :=
  act (f.rows hν) ξ

theorem ride_apply (ξ : sections (family ν)) (i : ℕ) :
    (f.ride hν ξ).val i = f.unitary hν (ξ.val i) := rfl

theorem ride_vacuum : f.ride hν (vacuum ν) = vacuum ν := by
  apply Subtype.ext
  funext i
  exact f.fixed hν

private theorem row_step (i : ℕ) : Commute ((f.rows hν).val i) (step hν) := by
  apply ContinuousLinearMap.ext
  exact f.commute hν

theorem ride_heat (p : ℕ → ℕ) (ξ : sections (family ν)) :
    f.ride hν (act (wholePower (step hν) (step_norm hν) p) ξ) =
      act (wholePower (step hν) (step_norm hν) p) (f.ride hν ξ) := by
  apply Subtype.ext
  funext i
  exact DFunLike.congr_fun ((f.row_step hν i).pow_right (p i)).eq (ξ.val i)

def motion (U : Ultrafilter ℕ) : Ambient ν U →L[ℂ] Ambient ν U :=
  operator U (f.rows hν)

theorem motion_vector (U : Ultrafilter ℕ) (ξ : sections (family ν)) :
    f.motion hν U (vector U ξ) = vector U (f.ride hν ξ) :=
  operator_vector U (f.rows hν) ξ

private theorem motion_square (U : Ultrafilter ℕ) : f.motion hν U * f.motion hν U = 1 := by
  apply operator_ext U
  intro ξ
  change f.motion hν U (f.motion hν U (vector U ξ)) = vector U ξ
  rw [motion_vector, motion_vector]
  apply congrArg (vector U)
  apply Subtype.ext
  funext i
  exact f.twice hν (ξ.val i)

theorem motion_twice (U : Ultrafilter ℕ) (x : Ambient ν U) :
    f.motion hν U (f.motion hν U x) = x :=
  DFunLike.congr_fun (f.motion_square hν U) x

theorem motion_norm_map (U : Ultrafilter ℕ) (x : Ambient ν U) :
    ‖f.motion hν U x‖ = ‖x‖ := by
  have hnorm : ‖f.motion hν U‖ ≤ 1 :=
    norm_operator U (A := f.rows hν) zero_le_one (.of_forall fun _ => f.row_bound hν)
  have h (y : Ambient ν U) : ‖f.motion hν U y‖ ≤ ‖y‖ :=
    ((f.motion hν U).le_of_opNorm_le hnorm y).trans_eq (one_mul _)
  have h' := h (f.motion hν U x)
  rw [motion_twice] at h'
  exact le_antisymm (h x) h'

theorem motion_smooth (U : Ultrafilter ℕ) (p : ℕ → ℕ) :
    Commute (f.motion hν U) (smooth hν U p) :=
  operator_commute U (X := f.rows hν) (Y := wholePower (step hν) (step_norm hν) p)
    (.of_forall fun i => (f.row_step hν i).pow_right (p i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry.Flip
end
