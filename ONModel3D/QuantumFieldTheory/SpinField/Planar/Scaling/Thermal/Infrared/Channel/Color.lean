module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Pattern

/-! Resolve the three complex charge patterns into real two-leg
quadratic forms. The charged pattern has two real components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel

open Crossing (polarization alternating reversed pairedCharge)

private def labels : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 4 → Fin 2) where
  toFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  invFun l := (l 0,l 1,l 2,l 3)
  left_inv _ := rfl
  right_inv l := by funext i; fin_cases i <;> rfl

private theorem labels_apply (p : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    labels p = ![p.1,p.2.1,p.2.2.1,p.2.2.2] := rfl

def color (s : Fin 4 → ℝ) (F : (Fin 4 → Fin 2) → ℝ) := ∑ l, polarization s l * F l

def trace (F : (Fin 4 → Fin 2) → ℝ) :=
  (F ![0,0,0,0] + F ![1,1,0,0] + F ![0,0,1,1] + F ![1,1,1,1])/4

def skew (F : (Fin 4 → Fin 2) → ℝ) :=
  (F ![1,0,0,1] - F ![0,1,0,1] - F ![1,0,1,0] + F ![0,1,1,0])/4

def diagonal (F : (Fin 4 → Fin 2) → ℝ) :=
  (F ![0,0,0,0] - F ![1,1,0,0] - F ![0,0,1,1] + F ![1,1,1,1])/4

def shear (F : (Fin 4 → Fin 2) → ℝ) :=
  (F ![1,0,0,1] + F ![0,1,0,1] + F ![1,0,1,0] + F ![0,1,1,0])/4

variable (F : (Fin 4 → Fin 2) → ℝ)

set_option maxHeartbeats 800000 in
theorem alternating_color : color alternating F = trace F + skew F := by
  rw [color,← Equiv.sum_comp labels]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,labels_apply]
  norm_num [polarization,alternating,Fin.prod_univ_four,Complex.mul_re,Complex.mul_im,trace,skew]
  ring

set_option maxHeartbeats 800000 in
theorem reversed_color : color reversed F = trace F - skew F := by
  rw [color,← Equiv.sum_comp labels]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,labels_apply]
  norm_num [polarization,reversed,Fin.prod_univ_four,Complex.mul_re,Complex.mul_im,trace,skew]
  ring

set_option maxHeartbeats 800000 in
theorem paired_color : color pairedCharge F = diagonal F + shear F := by
  rw [color,← Equiv.sum_comp labels]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,labels_apply]
  norm_num [polarization,pairedCharge,Fin.prod_univ_four,Complex.mul_re,Complex.mul_im,diagonal,shear]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
end
