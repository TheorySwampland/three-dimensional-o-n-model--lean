module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Pair

/-! The two lattice involutions lift to the whole-plane ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Lower.Symmetry (Flip)

open Ultra
open Cone.Ray (Ambient smooth)

variable (f : Flip)

theorem row_bound (β : Band) :
    ‖(unitary f β).toLinearIsometry.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact ((unitary f β).norm_map x).le

variable (b : ℕ → Band)

def rows : operators (family b) :=
  ⟨fun i => (unitary f (b i)).toLinearIsometry.toContinuousLinearMap, 1, fun i => row_bound f (b i)⟩

def ride (ξ : sections (family b)) : sections (family b) :=
  act (rows f b) ξ

theorem ride_apply (ξ : sections (family b)) (i : ℕ) :
    (ride f b ξ).val i = unitary f (b i) (ξ.val i) := rfl

theorem ride_vacuum : ride f b (vacuum b) = vacuum b := by
  apply Subtype.ext
  funext i
  exact fixed f (b i)

private theorem row_step (i : ℕ) : Commute ((rows f b).val i) (step (b i)) := by
  apply ContinuousLinearMap.ext
  exact commute f (b i)

theorem ride_heat (p : ℕ → ℕ) (ξ : sections (family b)) :
    ride f b (act (wholePower b p) ξ) =
      act (wholePower b p) (ride f b ξ) := by
  apply Subtype.ext
  funext i
  exact DFunLike.congr_fun ((row_step f b i).pow_right (p i)).eq (ξ.val i)

def motion (U : Ultrafilter ℕ) : Ambient b U →L[ℂ] Ambient b U :=
  operator U (rows f b)

theorem motion_vector (U : Ultrafilter ℕ) (ξ : sections (family b)) :
    motion f b U (vector U ξ) = vector U (ride f b ξ) :=
  operator_vector U (rows f b) ξ

private theorem motion_square (U : Ultrafilter ℕ) : motion f b U * motion f b U = 1 := by
  apply operator_ext U
  intro ξ
  change motion f b U (motion f b U (vector U ξ)) = vector U ξ
  rw [motion_vector, motion_vector]
  apply congrArg (vector U)
  apply Subtype.ext
  funext i
  exact twice f (b i) (ξ.val i)

theorem motion_twice (U : Ultrafilter ℕ) (x : Ambient b U) :
    motion f b U (motion f b U x) = x :=
  DFunLike.congr_fun (motion_square f b U) x

theorem motion_norm_map (U : Ultrafilter ℕ) (x : Ambient b U) :
    ‖motion f b U x‖ = ‖x‖ := by
  have hnorm : ‖motion f b U‖ ≤ 1 :=
    norm_operator U (A := rows f b) zero_le_one (.of_forall fun i => row_bound f (b i))
  have h (y : Ambient b U) : ‖motion f b U y‖ ≤ ‖y‖ :=
    ((motion f b U).le_of_opNorm_le hnorm y).trans_eq (one_mul _)
  have h' := h (motion f b U x)
  rw [motion_twice] at h'
  exact le_antisymm (h x) h'

theorem motion_smooth (U : Ultrafilter ℕ) (p : ℕ → ℕ) :
    Commute (motion f b U) (smooth b U p) :=
  operator_commute U (X := rows f b) (Y := wholePower b p)
    (.of_forall fun i => (row_step f b i).pow_right (p i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry
end
