module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Describe the delay interval at fixed absolute mark by the unique crossing of a decreasing function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Source (quadratic quadratic_nonneg)
open Source.Motion (Q Q_nonneg D_pos quadratic_atPoint quadratic_norm shiftTime atPoint)
open Source.Cap (gate gate_zero window window_range opposite_origin)
open Source.Lattice (quadratic_lower)
open Equator.Quiet.Sphere (chord)
variable {x y : Point 2} {n m j a b σ t v R B C H K s : ℝ}

variable {F G : Frame} {w w' : Window}

variable {L c u : ℝ} {z : Point 2}

def position (v : ℝ) (x : Point 2) := -(exp v) • x

def pull (q v : ℝ) := log (1+q*exp (-(2*v)))

theorem position_inv (v : ℝ) (x : Point 2) : position (-v) (position v x) = x := by
  rw [position,position,smul_smul,neg_mul_neg,exp_neg,inv_mul_cancel₀ (exp_pos v).ne',one_smul]

theorem position_norm (v : ℝ) (x : Point 2) :
    ‖position v x‖ = exp v*‖x‖ := by
  rw [position,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (exp_pos _)]

theorem pull_eq (σ v : ℝ) (x : Point 2) :
    pull (Q σ x) v = log (D σ (position (-v) x)) := by
  rw [pull,D,Q,Q,position,Source.Motion.quadratic_smul,neg_sq,← exp_natCast_mul]
  push_cast
  rw [show 2*(-v) = -(2*v) by ring]
  ring_nf

theorem pull_bounds (ha : 0 ≤ a) (hv : 0 ≤ v) :
    pull a v ∈ Icc 0 a := by
  have he := exp_le_one_iff.mpr (by linarith only [hv] : -(2*v) ≤ 0)
  refine ⟨log_nonneg (le_add_of_nonneg_right (by positivity)),
    (log_le_sub_one_of_pos (by positivity : 0 < 1+a*exp (-(2*v)))).trans ?_⟩
  rw [add_sub_cancel_left]
  exact mul_le_of_le_one_right ha he

theorem pull_anti (ha : 0 ≤ a) : Antitone (pull a) := by
  intro v w h
  unfold pull
  exact log_le_log (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h])) ha))

theorem crossing (ha : 0 ≤ a) : ∃ u ∈ Icc 0 a, pull a u = u := by
  have hi : Continuous (pull a) := by
    unfold pull
    exact Continuous.log (by fun_prop) (fun _ => by positivity)
  have he := intermediate_value_Icc' ha (hi.sub continuous_id).continuousOn
  obtain ⟨u,hu,hz⟩ := he (show (0:ℝ) ∈ _ from
    ⟨sub_nonpos.mpr (pull_bounds ha ha).2,sub_nonneg.mpr (pull_bounds ha le_rfl).1⟩)
  exact ⟨u,hu,sub_eq_zero.mp hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
