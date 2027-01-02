module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Fee.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the same spatial rate for the unweighted magnetic reading and for each normalized reference contribution. Three independent comparison errors fit the terminal precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Fee

open Real WordJet PowerSeries
open Density.Still (charge)

variable {n j k M A : ℕ} {J K W ε X D t : ℝ}

theorem reserve (hJ : 1 ≤ J) (hK : 1 ≤ K) (hX : 1 ≤ X)
    (hj : 2 ≤ j) (hw : W ≤ j)
    (ha : (M:ℝ)+total J K X+1 ≤ A) :
    exp (weight K X*W) * (3*exp (-(A:ℝ)*j)) ≤ exp (-(M:ℝ)*j) := by
  have h₃ : 3 ≤ exp (j:ℝ) :=
    (by linarith only [show (2:ℝ) ≤ j by exact_mod_cast hj] : (3:ℝ) ≤ j+1).trans (add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le)
    (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  have hh : weight K X ≤ total J K X := by
    unfold total group
    exact le_add_of_nonneg_right (by positivity)
  have h₀ := (mul_le_mul_of_nonneg_left hw (weight_nonneg hK hX)).trans
    (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
  linarith only [h₀,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) j)]

theorem pay (hJ : 1 ≤ J) (hK : 1 ≤ K) (hX : 1 ≤ X)
    (hj : 2 ≤ j) (hw : W ≤ j) (he : ε*j ≤ W)
    (hn : ((n+1:ℕ):ℝ) ≤ X*W) (ha : (M:ℝ)+total J K X+1 ≤ A)
    {b g : ℝ} (hb : 0 ≤ b) (hg : 0 ≤ g)
    {u v x y : Direction} (hu : testNorm k 1 u ≤ exp (weight K X*W))
    (hv : testNorm k 1 (v-x) ≤ exp (-(A:ℝ)*j))
    (hx : testNorm k 1 (x-y) ≤ exp (-(A:ℝ)*j))
    (hy : testNorm k 1 y ≤ exp (4*ε*j)*charge J (6*ε) j n*b*g + exp (-(A:ℝ)*j)) :
    testNorm k 1 (u*v) ≤ exp (total J K X*W)*b*g + exp (-(M:ℝ)*j) := by
  have ht : testNorm k 1 v ≤ exp (group J X*W)*b*g + 3*exp (-(A:ℝ)*j) := by
    have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (joint hJ hn he) hb) hg
    have h₁ := map_add_le_add (testNorm k 1) (v-x) x
    have h₂ := map_add_le_add (testNorm k 1) (x-y) y
    rw [sub_add_cancel] at h₁ h₂
    linarith only [hc,h₁,h₂,hv,hx,hy]
  refine (map_mul_le_mul _ _ _).trans ((mul_le_mul hu ht (apply_nonneg ..)
    (exp_pos _).le).trans ?_)
  rw [mul_add,total,add_mul,exp_add,← mul_assoc,← mul_assoc]
  exact add_le_add le_rfl (reserve hJ hK hX hj hw ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Fee
end
