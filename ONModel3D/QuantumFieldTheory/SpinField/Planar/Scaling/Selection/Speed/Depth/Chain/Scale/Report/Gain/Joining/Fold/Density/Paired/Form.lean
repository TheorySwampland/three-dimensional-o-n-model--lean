module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Restore
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The exterior price and the resolution of the inserted input have different roles. Only the additive error depends on the full size of a raw test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired

open Finset Real TreeJet WordJet
open scoped Classical

variable {Ω I : Type} [Fintype Ω] [Fintype I] {k j : ℕ}
    {Q : Model Ω} {P : Kernel Ω I} {r B H Y A η L : ℝ} {f g : I → Direction}

theorem nonneg (Q : Model Ω) (P : Kernel Ω I) (k : ℕ) (r : ℝ) (f g : I → Direction) :
    0 ≤ Wedge.area Q P k r f g :=
  sum_nonneg fun i _ => mul_nonneg (Q.charge_nonneg P i)
    (sum_nonneg fun t _ => mul_nonneg (Q.charge_nonneg P t) (apply_nonneg ..))

theorem error_bound (hh : 0 ≤ H) (he : 0 ≤ η) (he' : η ≤ 1) :
    (2*(1+1)+η)*η*(2*H*H) + 2*(2*H*η)*((1+1+η)*(H+H)+2*H*η)
      ≤ 42*H^2*η := by
  have h₂ : 2*H*η ≤ 2*H := mul_le_of_le_one_right (by positivity) he'
  have h₃ : (1+1+η)*(H+H) ≤ 3*(H+H) :=
    mul_le_mul_of_nonneg_right (by linarith only [he']) (by positivity)
  exact (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [he'] : 2*(1+1)+η ≤ 5) he) (by positivity : 0 ≤ 2*H*H))
    (mul_le_mul_of_nonneg_left (add_le_add h₃ h₂)
      (by positivity : 0 ≤ 2*(2*H*η)))).trans_eq (by ring)

theorem detector_sum (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hη : η ≤ 1) {u v : Direction}
    (hu : testNorm k r (u-v) ≤ A*(2*H*η))
    (hv : testNorm k r v ≤ A*((1+1+η)*H)) :
    testNorm k r u ≤ 5*A*H := by
  have hh := map_add_le_add (testNorm k r) (u-v) v
  rw [sub_add_cancel] at hh
  refine hh.trans ((add_le_add hu hv).trans ?_)
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_right (by positivity : 0 ≤ 2*H) hη)
    (mul_le_mul_of_nonneg_right (by linarith only [hη] : 1+1+η ≤ 3) hH)) hA).trans_eq ?_
  ring

def total (B G : ℝ) := B+G+10

def demand (B G M : ℝ) := M + B + 2*G + 50

structure Tested (k : ℕ) (r H A Y η : ℝ) (u v a b : Direction) (L : ℝ) : Prop where
  first : testNorm k r u ≤ 5*A*H
  second : testNorm k r v ≤ 5*A*H
  inserted : testNorm k r a ≤ 5*Y*H
  plain : testNorm k r b ≤ 5*Y*H
  difference : testNorm k r (u*b - v*a) ≤ A*Y*(4*L+42*H^2*η)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired
end
