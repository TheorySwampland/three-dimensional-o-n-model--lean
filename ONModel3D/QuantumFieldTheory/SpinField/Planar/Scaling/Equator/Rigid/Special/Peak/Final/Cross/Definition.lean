module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Single
import Mathlib.Tactic.Ring

/-! The central subtraction stays fixed under the motion.
The field derivative therefore consists of the change in
the removed source and a covariance with the full source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Insertion
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Cross

variable {F : Frame} {A : Observable} {u : ℝ}

def center (F : Frame) (u : ℝ) (A : Observable) (f : Point 2 → ℝ) :=
  bulk F u 0 f - A

def trim (F : Frame) (u : ℝ) (f : Point 2 → ℝ) :=
  F.field (F.removed u 0 f)

def slope (F : Frame) (u : ℝ) (f d : Point 2 → ℝ) :=
  -(bulk F u 0 f * trim F u d)

def first (F : Frame) (u : ℝ) (A : Observable) (f d : Point 2 → ℝ) :=
  F.mean f (slope F u f d) + cov F f (center F u A f) (F.field d)

def second (F : Frame) (u : ℝ) (A : Observable) (f d e : Point 2 → ℝ) :=
  F.mean f (bulk F u 0 f * trim F u d * trim F u e) +
    cov F f (slope F u f d) (F.field e) + cov F f (slope F u f e) (F.field d) +
    cum F f (center F u A f) (F.field d) (F.field e)

theorem cum_swap (F : Frame) (f : Point 2 → ℝ) (X Y Z : Observable) :
    cum F f X Y Z = cum F f X Z Y := by
  unfold cum cov
  rw [mul_right_comm X Y Z,mul_comm Y Z]
  ring

theorem symmetric (F : Frame) (u : ℝ) (A : Observable) (f d e : Point 2 → ℝ) :
    second F u A f d e = second F u A f e d := by
  unfold second
  rw [mul_right_comm (bulk F u 0 f), cum_swap _ _ _ (F.field d)]
  ring

theorem centered (F : Frame) (u : ℝ) (f ω : Point 2 → ℝ) :
    center F u ((F.correction u 0 ω * f 0) • F.point 0) f = F.insert u 0 f ω := by
  rw [center,Source.Insertion.insert_eq,Frame.position_zero]

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
