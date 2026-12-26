module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Setup
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
import Mathlib.Tactic.Abel

/-! Exchange the positive label at t while keeping x fixed. This
retains the actual two-leg reading at y, including when x and t
coincide, in the reverse estimate of exact.md (5). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

open NonGaussian Scaling.Collision
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Bridge.Arm (labels_cons labels_nil legSum_cons legSum_nil)
open Dipole (corr corr_dipole corr_leg)

variable {ν : State}

theorem swap (hν : IsFreeBoundaryState betaChi ν) (x t u v y : Site) :
    Split.U ν x t y y * Split.U ν x v y u ≤
      twoPoint ν (x-y) * corr ν (dipole x t u v y) +
      Split.U ν y y x v * Split.U ν x t u y := by
  have hU (a b c d : Site) :
      Split.U ν a b c d = corr ν (evaluation a * evaluation b / (evaluation c * evaluation d)) :=
    rfl
  rw [show Split.U ν y y x v = Split.U ν x v y y from Bridge.fourPoint_swap ν y y x v,
    hU,hU,hU,hU,← corr_dipole hν x y]
  refine (corr_leg hν _ _ t [u] [y,v] ?_).trans_eq ?_
  · simp only [labels_cons,labels_nil,mul_one]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  rw [legSum_cons,legSum_cons,legSum_nil,add_zero,dipole]
  congr 3 <;> apply Additive.ofMul.injective <;> simp only [sq,ofMul_div,ofMul_mul] <;> abel

theorem reverse (hν : IsFreeBoundaryState betaChi ν) {x t u v y : Site} {a D : ℝ}
    (hg : twoPoint ν (x-y) * (2 * twoPoint ν (v-u) + a) ≤ Split.U ν x v y u)
    (he : Split.U ν y y x v ≤ twoPoint ν (x-y) * D) :
    a * Split.U ν x t y y / 2 ≤ excess ν x t u v y + D / 2 * Split.U ν x t u y := by
  have hk := Split.nonneg hν x t y y
  have h : (2 * twoPoint ν (v-u) + a) * Split.U ν x t y y ≤
      corr ν (dipole x t u v y) + D * Split.U ν x t u y := by
    apply le_of_mul_le_mul_left _ (Threshold.twoPoint_pos hν (x-y))
    rw [← mul_assoc, mul_comm _ (Split.U ν x t y y)]
    refine (mul_le_mul_of_nonneg_left hg hk).trans ((swap hν x t u v y).trans ?_)
    rw [mul_add, ← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he (Split.nonneg hν x t u y))
  rw [excess]
  linarith only [h,mul_nonneg (Threshold.twoPoint_nonneg hν (v-u)) hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark
