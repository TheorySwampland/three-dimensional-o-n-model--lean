module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Integral.Speed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform motion near the support of an active cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

theorem Mode.motion (h : Mode a D) (hd : D ≤ H) (hh : 1 ≤ H) (hx : ‖x‖ ≤ e)
    (hy : ‖y‖ ≤ H) (he : ‖x+y‖ ≤ H) :
    MotionBound a x y e (10*H^2) := by
  have hs := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ H)
  have hp : 2*H ≤ 10*H^2 := by linarith only [hs,hh]
  have h₁ : 1 ≤ 10*H^2 := by linarith only [hp,hh]
  have h₂ (j : Fin 3) : |2*y j| ≤ 10*H^2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left (coord hy _) zero_le_two).trans hp
  have hr := (norm_nonneg x).trans hx
  have hn := mul_le_mul_of_nonneg_right h₁ hr
  refine ⟨h.value hd hh hy,?_,?_,?_,?_,?_⟩
  · rcases h with ⟨o,rfl,_⟩ | ⟨i,rfl⟩
    · rw [dilation_weight,abs_one]
      exact h₁
    rw [special_weight]
    exact h₂ _
  · intro j
    rcases h with ⟨o,rfl,_⟩ | ⟨i,rfl⟩
    · simp [Velocity.turn,dilation]
      positivity
    simpa [Velocity.turn,special] using h₂ j
  · rcases h with ⟨o,rfl,_⟩ | ⟨i,rfl⟩
    · simpa [dilation] using (show (0:ℝ) ≤ 10*H^2 by positivity)
    simpa [special] using h₁
  · intro j
    rcases h with ⟨o,rfl,_⟩ | ⟨i,rfl⟩
    · rw [dilation_value,dilation_value,Pi.add_apply,Pi.add_apply,Pi.add_apply,
        add_sub_add_left_eq_sub,add_sub_cancel_right]
      exact (coord hx j).trans (by simpa using hn)
    rw [special_value,special_value]
    exact (quadratic_change he hy (by simpa using hx : ‖x+y-y‖ ≤ e) i j).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hs]) hr)
  rcases h with ⟨o,rfl,_⟩ | ⟨i,rfl⟩
  · rw [dilation_weight,dilation_weight,sub_self,abs_zero]
    positivity
  rw [special_weight,special_weight,Pi.add_apply,← mul_sub,add_sub_cancel_right,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul (by linarith only [hp,hh]) (coord hx i) (abs_nonneg _) (by positivity)

def motionCost (D : ℝ) := 10*(D+36)^2

theorem Mode.near (h : Mode a D) (hd : 0 ≤ D)
    (hu : u ≤ 1) (hy : ‖y‖ ≤ D+2)
    (j : Fin 3) (w : Site) (hw : ‖w‖ ≤ 33*(u*exp F.t)) :
    |a.field F y j w| ≤ motionCost D := by
  have hp : ‖F.position w‖ ≤ 33*u := by
    rw [Frame.position_norm,div_le_iff₀ (exp_pos _),mul_assoc]
    exact hw
  exact h.value (by linarith only) (by linarith only [hd])
    ((norm_add_le ..).trans (by linarith only [hy,hp,hu])) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
