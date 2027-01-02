module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Finish
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Charge each of the two point reports at the same scale. The final exponent is independent of the absolute clock offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner.Adjacent

set_option maxHeartbeats 1800000
set_option maxRecDepth 4400
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1536

open Filter Finset Real TreeJet WordJet
open Density.Paired
open scoped Classical Topology

variable {θ B H G W : ℝ} {j k : ℕ} {P : ℝ} {u v a b : Direction} {L : ℝ}

def price (θ : ℝ) := exp (2*θ)

theorem price_one (h : 0 < θ) : 1 ≤ price θ := one_le_exp_iff.mpr (by positivity)

theorem equal (θ : ℝ) (j : ℕ) :
    exp (θ*j) * price θ ^ j = exp (3*θ*j) := by
  rw [price,← exp_natCast_mul,← exp_add]
  congr 1
  ring

theorem result (h : Tested k (Arm.test θ k j) (exp (G*j))
    (exp (3*θ*j)) (exp (3*θ*j)) (exp (-demand (price θ) G P*j)) u v a b L)
    (hj : 1 ≤ j) (he : θ ∈ Set.Ioc (0:ℝ) 1) (hl : 0 ≤ L) (hh : 4 ≤ exp (3*θ*j)) :
    Result k j j θ (price θ) (total (price θ) G) P L u v a b := by
  have h' : Tested k (Arm.test θ k j) (exp (G*j)) (exp (θ*j)*price θ^j)
      (exp (3*θ*j)) (exp (-demand (price θ) G P*j)) u v a b L := by
    rwa [equal]
  exact h'.finish hj he.1 he.2 (price_one he.1) le_rfl hl hh

def factor (W θ : ℝ) (j : ℕ) := 2*exp W*(exp (8*θ*j)*price θ^j)

theorem fixed (hW : 1 ≤ W) : 2*exp W ≤ exp (2*W) := by
  have hh : 2 ≤ exp W := (by linarith only [hW] : 2 ≤ W+1).trans (Real.add_one_le_exp _)
  rw [two_mul W,exp_add]
  exact mul_le_mul_of_nonneg_right hh (exp_pos _).le

theorem budget (hW : 1 ≤ W) (hj : θ*j ≤ 4*W) :
    factor W θ j * exp (θ*j) ≤ exp (46*W) := by
  have hf := fixed hW
  unfold factor
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf
    (by unfold price; positivity : 0 ≤ exp (8*θ*j) * price θ^j)) (exp_pos _).le).trans ?_
  rw [price,← exp_natCast_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner.Adjacent
end
