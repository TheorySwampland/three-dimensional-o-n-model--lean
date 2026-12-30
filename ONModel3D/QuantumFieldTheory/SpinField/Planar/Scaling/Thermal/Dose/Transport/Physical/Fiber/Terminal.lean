module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Probe

/-! The physical terminal test at the unit radius is exactly the positive ground vector. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}


open Thermal.Exclusion.Detection.Positive

variable (S : Stage M D P Ω J C l p) (g : Geometric D J C l)
    (h : Heated M D P C (unitRadial J l p) m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI

include g in
theorem fiber_terminal (χ : (F).Charge) :
    Cross.terminal χ ((motion S h I hI).terminal 1) = (F).ground χ := by
  have hv := (value_bottom h I hI χ).lowest S g h zero_le_one
  rw [one_add_one_eq_two,Real.rpow_neg zero_le_two] at hv
  refine value_injective h I hI ?_
  rw [Cross.terminal,value_smul,value_terminal,mul_one,hv,Complex.coe_smul,smul_smul,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos zero_lt_two _).ne',one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
