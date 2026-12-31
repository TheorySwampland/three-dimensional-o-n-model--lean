module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Pair

/-! Reversal of both spin components acts row by row on the whole-plane ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign

open Loop.Time

open Filter MeasureTheory StatisticalMechanics
open Recovery.Plane.Cone.Ray (Ambient smooth)
open Light.Plane (family step step_norm vacuum wholePower)
open Light.Ultra
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν)

theorem row_bound :
    ‖(unitary hν).toLinearIsometry.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact ((unitary hν).norm_map x).le

def rows : operators (family ν) :=
  ⟨fun _ => (unitary hν).toLinearIsometry.toContinuousLinearMap, 1, fun _ => row_bound hν⟩

def ride (ξ : sections (family ν)) : sections (family ν) :=
  act (rows hν) ξ

theorem ride_apply (ξ : sections (family ν)) (i : ℕ) :
    (ride hν ξ).val i = unitary hν (ξ.val i) := rfl

theorem ride_vacuum : ride hν (vacuum ν) = vacuum ν := by
  apply Subtype.ext
  funext i
  exact fixed hν

private theorem row_step (i : ℕ) : Commute ((rows hν).val i) (step hν) := by
  apply ContinuousLinearMap.ext
  exact commute hν

theorem ride_heat (p : ℕ → ℕ) (ξ : sections (family ν)) :
    ride hν (act (wholePower (step hν) (step_norm hν) p) ξ) =
      act (wholePower (step hν) (step_norm hν) p) (ride hν ξ) := by
  apply Subtype.ext
  funext i
  exact DFunLike.congr_fun ((row_step hν i).pow_right (p i)).eq (ξ.val i)

def motion (U : Ultrafilter ℕ) : Ambient ν U →L[ℂ] Ambient ν U :=
  operator U (rows hν)

theorem motion_vector (U : Ultrafilter ℕ) (ξ : sections (family ν)) :
    motion hν U (vector U ξ) = vector U (ride hν ξ) :=
  operator_vector U (rows hν) ξ

private theorem motion_square (U : Ultrafilter ℕ) : motion hν U * motion hν U = 1 := by
  apply operator_ext U
  intro ξ
  change motion hν U (motion hν U (vector U ξ)) = vector U ξ
  rw [motion_vector, motion_vector]
  apply congrArg (vector U)
  apply Subtype.ext
  funext i
  exact twice hν (ξ.val i)

theorem motion_twice (U : Ultrafilter ℕ) (x : Ambient ν U) :
    motion hν U (motion hν U x) = x :=
  DFunLike.congr_fun (motion_square hν U) x

theorem motion_norm_map (U : Ultrafilter ℕ) (x : Ambient ν U) :
    ‖motion hν U x‖ = ‖x‖ := by
  have hnorm : ‖motion hν U‖ ≤ 1 :=
    norm_operator U (A := rows hν) zero_le_one (.of_forall fun _ => row_bound hν)
  have h (y : Ambient ν U) : ‖motion hν U y‖ ≤ ‖y‖ :=
    ((motion hν U).le_of_opNorm_le hnorm y).trans_eq (one_mul _)
  have h' := h (motion hν U x)
  rw [motion_twice] at h'
  exact le_antisymm (h x) h'

theorem motion_smooth (U : Ultrafilter ℕ) (p : ℕ → ℕ) :
    Commute (motion hν U) (smooth hν U p) :=
  operator_commute U (X := rows hν) (Y := wholePower (step hν) (step_norm hν) p)
    (.of_forall fun i => (row_step hν i).pow_right (p i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign
end
