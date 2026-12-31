module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Pass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compress both the graph space and its retained coordinates.
The template itself need not commute with the compression.
Its correction has zero low coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

variable {E U V H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

structure Section (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  push : V →L[ℝ] E
  pull : E →L[ℝ] V
  identity : ∀ v, pull (push v) = v

namespace Section

variable (a : Section E V) (b : Section U H)
    (Q : E →L[ℝ] U) (S : U →L[ℝ] E)

def part (T : E →L[ℝ] E) := a.pull.comp (T.comp a.push)

def read := b.pull.comp (Q.comp a.push)
def insert := a.pull.comp (S.comp b.push)
def loss := a.push.comp (a.insert b S) - S.comp b.push

def Fits : Prop := ∀ x, Q (a.push (a.pull x)) = b.push (b.pull (Q x))

variable {a b Q S} (h : a.Fits b Q)
include h

theorem Fits.lift (x : E) : a.read b Q (a.pull x) = b.pull (Q x) := by
  change b.pull (Q (a.push (a.pull x))) = _
  rw [h,b.identity]

theorem Fits.project (hs : ∀ y, Q (S y) = y) (y : H) :
    a.read b Q (a.insert b S y) = y := by
  change a.read b Q (a.pull (S (b.push y))) = _
  rw [h.lift,hs,b.identity]

theorem Fits.high {x : V} (hx : a.read b Q x = 0) : Q (a.push x) = 0 := by
  have he := h (a.push x)
  rw [a.identity] at he
  exact he.trans ((congrArg b.push hx).trans (map_zero _))

theorem Fits.loss_zero (hs : ∀ y, Q (S y) = y) (y : H) : Q (a.loss b S y) = 0 := by
  change Q (a.push (a.pull (S (b.push y))) - S (b.push y)) = _
  rw [map_sub,h,hs,b.identity,sub_self]

theorem Fits.decay {T : E →L[ℝ] E} {c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ x, Q x = 0 → ‖T x‖ ≤ c*‖x‖) {x : V} (hx : a.read b Q x = 0) :
    ‖a.part T x‖ ≤ ‖a.pull‖ * c * ‖a.push‖ * ‖x‖ := by
  refine (a.pull.le_opNorm (T (a.push x))).trans ?_
  rw [mul_assoc _ ‖a.push‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((ht _ (h.high hx)).trans
    (mul_le_mul_of_nonneg_left (a.push.le_opNorm x) hc)) (norm_nonneg _)

theorem Fits.correct {T : E →L[ℝ] E} {c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ x, Q x = 0 → ‖T x‖ ≤ c*‖x‖) (hs : ∀ y, Q (S y) = y)
    (L : H ≃L[ℝ] H) :
    ‖T.comp ((a.loss b S).comp L.symm.toContinuousLinearMap)‖ ≤
      c * ‖a.loss b S‖ * ‖L.symm.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [mul_assoc _ ‖L.symm.toContinuousLinearMap‖,mul_assoc]
  exact (ht _ (h.loss_zero hs (L.symm y))).trans
    (mul_le_mul_of_nonneg_left (((a.loss b S).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (L.symm.toContinuousLinearMap.le_opNorm y) (norm_nonneg _))) hc)

end Section

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
