module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Scale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On compact future tests the circle transformation is an
involution, and its support follows the point transformation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley

open Critical MeasureTheory Real Filter Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open scoped Topology

variable {x : Point 2}

theorem reciprocal (hx : x ∈ future) : weight (point x) * weight x = 1 := by
  have hh := normalized (upper hx)
  rw [image hx,axis hx] at hh
  have he : 1 - 2 * weight x * x 2 + weight x * (1-height x) + 1 = 2 * weight x := by
    linarith only [normalized hx]
  rw [he] at hh
  linarith only [hh]

theorem twice (hx : x ∈ future) : point (point x) = x := by
  ext i
  fin_cases i
  · change point (point x) 0 = x 0
    rw [zero,zero,← mul_assoc,reciprocal hx,one_mul]
  · change point (point x) 1 = x 1
    rw [one,one,← mul_assoc,reciprocal hx,one_mul]
  change point (point x) 2 = x 2
  rw [two,two,sub_add_cancel,← mul_assoc,reciprocal hx,one_mul,add_sub_cancel_right]

variable {Q : FieldLaw 2} {c Δ : ℝ} (d : Scalar.Law Q c Δ) (a : Scalar.Test Q c)

def transform := a.circle d pole positive

theorem apply (x : Point 2) : (transform d a).f x = weight x ^ (3-Δ) * a.f (point x) :=
  Disk.circleTest_apply Δ pole positive a.inside x

theorem support (hx : x ∈ tsupport ⇑(transform d a).f) : point x ∈ tsupport ⇑a.f := by
  have hy : x ∈ future := (transform d a).upper x hx
  have ho : IsOpen future := isOpen_lt continuous_const (continuous_apply 0)
  have hc : ContinuousAt point x :=
    (Disk.turn_smooth pole side).continuousOn.continuousAt (ho.mem_nhds hy)
  apply mem_closure_iff_frequently.mpr
  refine hc.frequently ((mem_closure_iff_frequently.mp hx).mono ?_)
  intro y h
  change a.f (point y) ≠ 0
  intro he
  exact h (by rw [apply,he,mul_zero])

theorem involution : transform d (transform d a) = a := by
  refine Scalar.Test.ext (SchwartzMap.ext fun x => ?_)
  by_cases hx : x ∈ future
  · rw [apply,apply,twice hx,← mul_assoc,← mul_rpow (pos hx).le (pos (upper hx)).le,
      mul_comm (weight x),reciprocal hx,one_rpow,one_mul]
  have he (b : Scalar.Test Q c) : b.f x = 0 := by
    by_contra hn
    exact hx (b.upper x (subset_closure hn))
  rw [he,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cayley
