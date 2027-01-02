module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Swing.Load
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combine the signed word estimate with its shell discount before subtracting the vacant column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Swing

open Filter Finset Asymptotics Meet Network
open Network.Flow (Frame Tuning Wide Sphere pad)
open Network.Flow.Mark (Space Book)
open Selection.Path Selection.Path.Series
open Move Secant PowerSeries WordJet
open Meet.Resolvent (Sequence)
open Real (log exp)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {A B C₀ C W : ℝ} {v : Flow.Family} {g : Sphere} {k j n T M : ℕ}

variable {b t : ℝ} {x y z : Direction}

theorem combine (hv : testNorm k 1 x ≤ b*exp W) (hb : exp t*b ≤ exp (A*W)) :
    testNorm k 1 x ≤ exp ((A+1)*W-t) := by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm]
  refine (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb (Real.exp_pos W).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

theorem contrast (hw : 1 ≤ W) (hA : 0 ≤ A) (hx : testNorm k 1 x ≤ exp (A*W-t))
    (hy : testNorm k 1 y ≤ exp (A*W)) (hz : testNorm k 1 z ≤ exp (A*W-t)) :
    testNorm k 1 (x-y*z) ≤ 2*exp (2*A*W-t) := by
  have hu := mul_nonneg hA (zero_le_one.trans hw)
  refine (map_sub_le_add ..).trans ?_
  rw [two_mul]
  exact add_le_add (hx.trans (Real.exp_le_exp.mpr (by linarith only [hu])))
    ((map_mul_le_mul ..).trans ((mul_le_mul hy hz (apply_nonneg ..) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)))

theorem scaled {D : ℝ} (hD : 1 ≤ D) (hw : 1 ≤ W) (A t : ℝ) :
    D * (2*exp (2*A*W-t)) ≤ exp ((2*A+2*D)*W-t) := by
  have h₀ : D*2 ≤ exp (2*D*W) :=
    (by rw [mul_comm D]; exact le_mul_of_one_le_right (by positivity) hw : D*2 ≤ 2*D*W).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Swing
end
