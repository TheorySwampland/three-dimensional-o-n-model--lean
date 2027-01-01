module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Spatial.Result
import Mathlib.Tactic.Positivity

/-! The geometric part of a single moving estimate.
The annulus exponent is fixed before the width of the sensor.
All bounds here are polynomial in the annulus radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

structure Chart where
  t : ℝ
  s : ℝ
  n : ℝ
  u : ℝ
  shift : t ∈ Icc (0:ℝ) 1
  curve : s ∈ Icc (exp (-n)) (exp n)
  deep : 1 ≤ n
  path : u ∈ Icc (0:ℝ) 1

namespace Chart

variable (p : Chart)

def R := exp p.n
def domain (y : Point 2) := ‖y‖ ≤ 12*p.R^2
def x := original p.t p.s p.u

theorem pos : 0 < p.s := (exp_pos _).trans_le p.curve.1
theorem one : 1 ≤ p.R := one_le_exp (zero_le_one.trans p.deep)
theorem large : 0 < p.R := exp_pos _
theorem inverse : p.s⁻¹ ≤ p.R := by
  rw [inv_le_comm₀ p.pos p.large,R,← exp_neg]
  exact p.curve.1

theorem zero : p.domain 0 := by
  unfold domain
  rw [norm_zero]
  positivity

theorem tread : 1 ≤ exp p.t := one_le_exp p.shift.1

end Chart

variable {V : Type*} [NormedAddCommGroup V]

def Regular (f : Chart → Point 2 → V) : Prop :=
  ∃ P : ℝ → ℝ, Moderate P ∧ ∀ p : Chart,
    (∀ y, p.domain y → ‖f p y‖ ≤ P p.R) ∧
    (∀ y, p.domain y → ∀ z, p.domain z → ‖f p y-f p z‖ ≤ P p.R * ‖y-z‖)

theorem nonnegative {P : ℝ → ℝ} (h : Moderate P) (p : Chart) : 0 ≤ P p.R := by
  obtain ⟨_,hi⟩ := h
  exact (hi p.R p.one).1

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
