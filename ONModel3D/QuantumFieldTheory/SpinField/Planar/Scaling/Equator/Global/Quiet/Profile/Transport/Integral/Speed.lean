module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Replace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial bounds for the two families of infinitesimal motions. -/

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


def Mode (a : Velocity) (D : ℝ) :=
  (∃ o, a = dilation o ∧ ‖o‖ ≤ D) ∨ ∃ i, a = special i

theorem coord (hx : ‖x‖ ≤ D) (i : Fin 3) : |x i| ≤ D :=
  (norm_le_pi_norm x i).trans hx

theorem square_change (hx : ‖x‖ ≤ D) (hy : ‖y‖ ≤ D) (he : ‖x-y‖ ≤ e) (i j : Fin 3) :
    |x i*x j-y i*y j| ≤ 2*D*e := by
  have hd := (norm_nonneg x).trans hx
  have h₁ := mul_le_mul (coord hx i) (coord he j) (abs_nonneg _) hd
  have h₂ := mul_le_mul (coord hy j) (coord he i) (abs_nonneg _) hd
  simp only [Pi.sub_apply,← abs_mul] at h₁ h₂
  rw [show x i*x j-y i*y j = x i*(x j-y j)+y j*(x i-y i) by ring]
  exact ((abs_add_le ..).trans (add_le_add h₁ h₂)).trans_eq (by ring)

theorem quadratic_change (hx : ‖x‖ ≤ D) (hy : ‖y‖ ≤ D) (he : ‖x-y‖ ≤ e)
    (i j : Fin 3) :
    |Velocity.quadratic i x j - Velocity.quadratic i y j| ≤ 10*D*e := by
  have hd := (norm_nonneg x).trans hx
  have hp := (norm_nonneg (x-y)).trans he
  have h₁ : |2*x i*x j - 2*y i*y j| ≤ 2*(2*D*e) := by
    rw [mul_assoc,mul_assoc,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (square_change hx hy he i j) zero_le_two
  have h₂ : |(if i = j then ∑ k, x k ^ 2 else 0) -
      (if i = j then ∑ k, y k ^ 2 else 0)| ≤ 3*(2*D*e) := by
    split
    · rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      simpa [sq] using Finset.sum_le_sum (s := Finset.univ)
        (fun k _ => square_change hx hy he k k)
    rw [sub_zero,abs_zero]
    positivity
  rw [Velocity.quadratic,Velocity.quadratic,sub_sub_sub_comm]
  exact ((abs_sub ..).trans (add_le_add h₁ h₂)).trans_eq (by ring)

theorem Mode.value (h : Mode a D) (hd : D ≤ H) (hh : 1 ≤ H) (hx : ‖x‖ ≤ H)
    (j : Fin 3) : |a.value x j| ≤ 10*H^2 := by
  have hs := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ H)
  rcases h with ⟨o,rfl,ho⟩ | ⟨i,rfl⟩
  · rw [dilation_value,Pi.add_apply]
    refine (abs_add_le ..).trans ((add_le_add (coord ho j) (coord hx j)).trans ?_)
    linarith only [hd,hh,hs]
  have he := quadratic_change hx (show ‖(0:Point 2)‖ ≤ H by simpa using
    (zero_le_one.trans hh)) (by simpa using hx : ‖x-(0:Point 2)‖ ≤ H) i j
  simpa [special,Velocity.value,Velocity.quadratic,sq,mul_assoc] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
