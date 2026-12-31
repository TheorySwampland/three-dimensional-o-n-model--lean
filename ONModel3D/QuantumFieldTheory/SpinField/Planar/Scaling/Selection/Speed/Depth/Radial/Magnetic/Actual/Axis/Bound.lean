module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Size

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A bounded number of time differences preserves both bounds,
without changing the moments used to test the signed laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis

open Critical Filter Module Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (unitTest average)
open LocalTest (regular)
open Letter.Packet.Field (Model)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)


open Real (exp)
open Letter.Period.Local.Control (size_sub)
open Letter.Center.Test (orbit orbit_zero orbit_succ commute poisson green)
open Meet.Reading.Orbit.Moment (size size_nonneg)

variable {v} {H : ℤ → State v} {G : ℤ → Dual ℝ (Test v)}


theorem Bounded.diff (h : Bounded v H) : Bounded v (diff H) := by
  intro k p hp γ hγ
  obtain ⟨C,hC,hb⟩ := h k p hp γ hγ
  have hw := growth_pos γ 1
  refine ⟨C * growth γ 1 + C,by positivity,fun j => ?_⟩
  refine (size_sub k hp (H (j+1)).val (H j).val).trans ?_
  refine (add_le_add ((hb _).trans
    (mul_le_mul_of_nonneg_left (shifted hγ.le j 1) hC.le)) (hb _)).trans_eq ?_
  ring

theorem Priced.diff (h : Priced v G) : Priced v (diff G) := by
  obtain ⟨k,p,hp,h⟩ := h
  refine ⟨k,p,hp,fun γ hγ => ?_⟩
  obtain ⟨C,hC,hb⟩ := h γ hγ
  have hw := growth_pos γ 1
  refine ⟨C * growth γ 1 + C,by positivity,fun j f => ?_⟩
  have hu (a b : ℝ) : |a-b| ≤ |a|+|b| := by simpa using abs_sub_le a 0 b
  refine (hu _ _).trans ((add_le_add (hb (j+1) f) (hb j f)).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (size_nonneg ..)
  exact (add_le_add (mul_le_mul_of_nonneg_left (shifted hγ.le j 1) hC.le) le_rfl).trans_eq (by ring)

theorem Bounded.iter (h : Bounded v H) (n : ℕ) : Bounded v (Axis.diff^[n] H) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.diff

theorem Priced.iter (h : Priced v G) (n : ℕ) : Priced v (Axis.diff^[n] G) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.diff

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
