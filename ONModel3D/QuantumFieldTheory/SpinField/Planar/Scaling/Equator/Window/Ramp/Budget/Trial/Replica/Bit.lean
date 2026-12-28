module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Quadratic
import Mathlib.Tactic.Ring

/-! A single fair answer has zero linear term and identity covariance,
even for repeated spin labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

open MeasureTheory Filter Finset StatisticalMechanics
open Magnetic Magnetic.Joint
open scoped ENNReal Topology

variable {k : ℕ}

def linear (y : Relay.Bit) (v : Channel.Vector) : ℝ :=
  ∑ l, Relay.answer y l * v l

theorem linear_sum (v : Channel.Vector) : ∑ y, linear y v = 0 := by
  rw [Relay.sum_bit]
  simp [linear,Fin.sum_univ_two,Relay.answer,Relay.sign]
  ring

theorem linear_square (v : Channel.Vector) :
    ∑ y, (linear y v)^2 = 4 * ∑ l, (v l)^2 := by
  rw [Relay.sum_bit]
  simp [linear,Fin.sum_univ_two,Relay.answer,Relay.sign]
  ring

theorem linear_total (v : Fin k → Channel.Vector) (y : Relay.Bit) :
    ∑ i, linear y (v i) = linear y (∑ i, v i) := by
  simp only [linear,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

def second (v : Fin k → Channel.Vector) : ℝ :=
  ∑ l, (((∑ i, v i l)^2 - ∑ i, (v i l)^2) / 2)

theorem continuous_second : Continuous (second (k := k)) := by
  unfold second
  fun_prop

theorem quadratic_sum (v : Fin k → Channel.Vector) :
    ∑ y, quadratic univ (fun i => linear y (v i)) = 4 * second v := by
  unfold quadratic second
  simp only [linear_total,← Finset.sum_div,Finset.sum_sub_distrib,linear_square,Finset.sum_apply]
  rw [Finset.sum_comm (f := fun y i => linear y (v i) ^ 2)]
  simp only [linear_square, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i l => v i l ^ 2)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica
end
