module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Orient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Descent
import Mathlib.Tactic.Positivity

/-! A heated vector in the true plane ultraproduct is determined against
any bounded additive functional by a sufficiently distant spatial ray. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray

open Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Light.Plane (family Whole)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (U : Ultrafilter ℕ) (i : Fin 2) (s : Bool)

abbrev Ambient (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ℕ) :=
  Light.Ultra.Space U (family ν)

def move (p : ℕ → ℕ) : Ambient ν U →L[ℂ] Ambient ν U :=
  raiseTo U (turn hν i s) (turn_norm hν i s) p

def smooth (l : ℕ → ℕ) : Ambient ν U →L[ℂ] Ambient ν U :=
  raiseTo U (Light.Plane.step hν) (Light.Plane.step_norm hν) l

theorem move_zero : move hν U i s 0 = 1 := raiseTo_zero U _ _

theorem move_norm (p : ℕ → ℕ) : ‖move hν U i s p‖ ≤ 1 := raiseTo_norm U _ _ p

theorem move_smooth (p l : ℕ → ℕ) :
    Commute (move hν U i s p) (smooth hν U l) :=
  raiseTo_commute U _ _ _ _ p l (turn_step hν i s)

theorem move_steps (k p : ℕ → ℕ) (a : ℕ) :
    move hν U i s (a • k+p) = (move hν U i s k)^a * move hν U i s p := by
  unfold move
  rw [raiseTo_add,raiseTo_mul]

variable {l : ℕ → ℕ} (hl : Tendsto l U atTop)
include hl

theorem difference (m : ℕ) (hm : 0 < m) :
    ‖(1-move hν U i s (stride m l))^m * smooth hν U l‖ ≤ (1/8:ℝ)^m := by
  apply raiseTo_difference U _ _ _ _ _ _ _ (by positivity)
  filter_upwards [stride_eventually hl hm] with n hn
  exact turn_high hν i s _ _ _ hn.1 hn.2.1

theorem smooth_error (x : Ambient ν U) (m : ℕ) (hm : 0 < m) (p : ℕ → ℕ) :
    ‖((1-move hν U i s (stride m l))^m) (move hν U i s p (smooth hν U l x))‖ ≤
      (1/8:ℝ)^m * ‖x‖ := by
  have he : move hν U i s p (smooth hν U l x) =
      smooth hν U l (move hν U i s p x) := by
    exact congrArg (fun A : Ambient ν U →L[ℂ] Ambient ν U => A x)
      (move_smooth hν U i s p l).eq
  rw [he]
  exact (((1-move hν U i s (stride m l))^m * smooth hν U l).le_of_opNorm_le
    (difference hν U i s hl m hm) _).trans
    (mul_le_mul_of_nonneg_left
      (((move hν U i s p).le_of_opNorm_le (move_norm hν U i s p) x).trans_eq (one_mul _))
      (by positivity))

theorem vanish (x : Ambient ν U) {K : ℝ} (hk : 0 ≤ K) {f : Ambient ν U → ℂ}
    (hf : ∀ y z, f (y+z) = f y + f z) (hbound : ∀ y, ‖f y‖ ≤ K * ‖y‖)
    (N : ℕ) (hz : ∀ p, Far U l N p → f (move hν U i s p (smooth hν U l x)) = 0) :
    f (smooth hν U l x) = 0 :=
  descend hl (move_norm hν U i s) (move_steps hν U i s)
    (smooth_error hν U i s hl x) hk hf hbound (move_zero hν U i s) N hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray
end
