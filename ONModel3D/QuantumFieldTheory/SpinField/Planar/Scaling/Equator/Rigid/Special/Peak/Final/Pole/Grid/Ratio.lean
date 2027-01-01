module

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Cancel the denominator using first-order bounds on both numerator and partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid

open Real Set

def charge (B C : ℝ) := (1+B)*(2*C + (2*C)^2)

theorem charge_pos {B C : ℝ} (hb : 0 ≤ B) (hc : 0 < C) : 0 < charge B C := by
  unfold charge
  positivity

theorem normalize {a b D E B C s r y z : ℝ} (hD : 0 < D)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (h₀ : |b*E-a*D| ≤ 2*r*(C*D)) (h₁ : |E-D| ≤ 2*r*(C*D))
    (h₂ : |b*E-(a*D-s*y)| ≤ 2*r^2*(C*D)) (h₃ : |E-(D-s*z)| ≤ 2*r^2*(C*D)) :
    |b-(a+((a*z-y)/D)*s)| ≤ charge B C*r^2 := by
  have hB := (abs_nonneg b).trans hb
  have hu : |b-a| ≤ (1+B)*(2*C)*r := by
    apply le_of_mul_le_mul_right _ hD
    rw [show |b-a| * D = |(b-a)*D| by rw [abs_mul,abs_of_pos hD]]
    rw [show (b-a)*D = b*E-a*D - b*(E-D) by ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul b]
    refine (add_le_add h₀ (mul_le_mul hb h₁ (abs_nonneg _) hB)).trans_eq ?_
    ring
  apply le_of_mul_le_mul_right _ hD
  calc
    _ = |(b-(a+((a*z-y)/D)*s))*D| := by rw [abs_mul,abs_of_pos hD]
    _ = |(b*E-(a*D-s*y)) - a*(E-(D-s*z)) - (b-a)*(E-D)| := by
        congr 1
        field_simp
        ring
    _ ≤ |b*E-(a*D-s*y)| + |a*(E-(D-s*z))| + |(b-a)*(E-D)| :=
      (abs_sub ..).trans (add_le_add (abs_sub ..) le_rfl)
    _ ≤ _ := by
      rw [abs_mul a,abs_mul (b-a)]
      refine (add_le_add (add_le_add h₂ (mul_le_mul ha h₃ (abs_nonneg _) hB))
        (mul_le_mul hu h₁ (abs_nonneg _) (by positivity))).trans_eq ?_
      unfold charge
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
