module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Cases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reinsert the centered input into a larger output space. The
output is only recentered in the projection to the low coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

namespace Tower

variable {W E V U J : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup J] [NormedSpace ℝ J]
    {k h : ℝ}

structure Gate (a : Projection.Section E V) (o : Projection.Section E W) : Prop where
  absorb : ∀ x, a.pull (o.push (o.pull x)) = a.pull x

namespace Gate

variable (a : Projection.Section E V) (o : Projection.Section E W)
    (q : V →L[ℝ] J) (s : J →L[ℝ] V) (T : E →L[ℝ] E)

def enter := a.pull.comp o.push
def leave := o.pull.comp a.push

def low := q.comp (enter a o)
def rep := (leave a o).comp s
def send := o.pull.comp (T.comp (a.push.comp (enter a o)))

def price (k : ℝ) :=
  max 1 (max (‖o.pull‖*k) (‖o.pull‖*k*‖a.push‖*‖enter a o‖))

variable {a o} (g : Gate a o)

include g in
theorem retract (x : V) : enter a o (leave a o x) = x := (g.absorb _).trans (a.identity x)

include g in
theorem project (hs : ∀ x, q (s x) = x) (x : J) : low a o q (rep a o s x) = x := by
  change q (enter a o (leave a o (s x))) = x
  rw [g.retract,hs]

include g in
theorem action {R : J ≃L[ℝ] J} {Y : J →L[ℝ] E}
    (ht : ∀ x, T (a.push (s x)) = Y (R x)) (x : J) :
    send a o T (rep a o s x) = o.pull (Y (R x)) := by
  change o.pull (T (a.push (enter a o (leave a o (s x))))) = _
  rw [g.retract,ht]

include g in
theorem near {Y : J →L[ℝ] E} {A : J →L[ℝ] V} (hy : ∀ x, a.pull (Y x) = A x)
    (ha : ‖1-q.comp A‖ ≤ 1/2) : ‖1-(low a o q).comp (o.pull.comp Y)‖ ≤ 1/2 := by
  have he : (low a o q).comp (o.pull.comp Y) = q.comp A :=
    ContinuousLinearMap.ext fun x => congrArg q ((g.absorb _).trans (hy x))
  rwa [he]

theorem contract {P : E →L[ℝ] U} {b : Projection.Section U J} (hf : a.Fits b P)
    (hk : 0 ≤ k) (hh : 0 ≤ h) (ht : ∀ x, P x = 0 → ‖T x‖ ≤ k*h*‖x‖)
    (x : W) (hx : low a o (a.read b P) x = 0) :
    ‖send a o T x‖ ≤ price a o k * h * ‖x‖ := by
  have h₀ : P (a.push (enter a o x)) = 0 := hf.high hx
  have h₂ := ht _ h₀
  have h₃ := (a.push.le_opNorm (enter a o x)).trans (mul_le_mul_of_nonneg_left
    ((enter a o).le_opNorm x) (norm_nonneg _))
  have h₄ : ‖o.pull‖*k*‖a.push‖*‖enter a o‖ ≤ price a o k :=
    (le_max_right ..).trans (le_max_right ..)
  refine (o.pull.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (h₂.trans
    (mul_le_mul_of_nonneg_left h₃ (by positivity))) (norm_nonneg _)).trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₄ hh) (norm_nonneg _))

end Gate

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
