module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inner.Adjacent.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Cost
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Return the second observation to its own magnetic unit. The shared determinant thereby gives the pointwise difference of the two true logarithmic insertions. -/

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

variable {θ G W L ρ : ℝ} {j P M k : ℕ} {u v a b X Y r : Direction}

theorem enlarge (hW : 1 ≤ W) (hw : W ≤ j) (H : ℝ) :
    2*exp W*exp (H*j) ≤ exp ((H+2)*j) := by
  refine (mul_le_mul_of_nonneg_right (fixed hW) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [hw]

theorem scale (hW : 1 ≤ W) (hw : W ≤ j)
    (hr : testNorm k 1 r ≤ 2*exp W)
    (h : Result k j j θ (price θ) G ((P:ℝ)+2) L u v a b) :
    testNorm k 1 (u*(r*b)-v*(r*a)) ≤ factor W θ j * L + exp (-(P:ℝ)*j) := by
  rw [show u*(r*b)-v*(r*a) = r*(u*b-v*a) by ring]
  refine (map_mul_le_mul ..).trans ((mul_le_mul hr h.difference (apply_nonneg ..)
    (by positivity)).trans ?_)
  rw [mul_add,factor,← mul_assoc]
  refine add_le_add le_rfl ?_
  have he := enlarge hW hw (-((P:ℝ)+2))
  rwa [show -((P:ℝ)+2)+2 = -(P:ℝ) by ring] at he

theorem cancel (hj : 6 ≤ j) (hW : 1 ≤ W) (hw : W ≤ j)
    (hθ : θ*j ≤ 4*W) (he : 0 < θ) (hG : 0 ≤ G)
    (hP : G+2+46+M+1 ≤ P) (hρ : 0 ≤ ρ)
    (hr : testNorm k 1 r ≤ 2*exp W)
    (h : Result k j j θ (price θ) G ((P:ℝ)+2) L u v a b)
    (hl : L ≤ exp (θ*j)*ρ + exp (-(P:ℝ)*j))
    (h₀ : testNorm k 1 (1-v) ≤ exp (-(P:ℝ)*j))
    (h₁ : testNorm k 1 (X-u) ≤ exp (-(P:ℝ)*j))
    (h₂ : testNorm k 1 (1-r*b) ≤ exp (-(P:ℝ)*j))
    (h₃ : testNorm k 1 (Y-r*a) ≤ exp (-(P:ℝ)*j)) :
    testNorm k 1 (X-Y) ≤ exp (46*W)*ρ + exp (-(M:ℝ)*j) := by
  have hm : exp (G*j) ≤ exp ((G+2)*j) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hy := (map_mul_le_mul (testNorm k 1) r a).trans
    ((mul_le_mul hr h.inserted (apply_nonneg ..) (by positivity)).trans (enlarge hW hw G))
  have hc := Lag.Puncture.Merge.cancel hj (zero_le_one.trans hW) hw (by positivity : 0 ≤ G+2)
    (by norm_num : (0:ℝ) ≤ 46) (by unfold factor price; positivity : 0 ≤ factor W θ j)
    (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ θ*j)) (budget hW hθ) hρ hP h₁ h₀ h₂ h₃
    (h.first.trans hm) (h.second.trans hm) hy (scale hW hw hr h) hl
  rwa [one_mul] at hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner.Adjacent
end
