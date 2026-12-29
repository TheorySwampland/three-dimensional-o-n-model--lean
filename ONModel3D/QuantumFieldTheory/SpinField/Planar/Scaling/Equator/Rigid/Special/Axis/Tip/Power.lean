module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Point
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Factor the real amplitude into the physical magnification and the relative weight across one window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip

variable {a b z x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Set.Ioo (-a) b) (hz : a*z+b ≠ 0) (hs : 0 < 1 + skew a b z*x)

include ha hb

theorem center_ne (hz : a*z+b ≠ 0) : center a b z ≠ 0 :=
  div_ne_zero hz (add_pos ha hb).ne'

include hx hz hs

theorem power (hu : z ≠ 0) (q : ℝ) :
    |z|^(q/2) * unit a b^(q/2) * (a+b)^(q/2) *
      (1+(-1/b)*x)^(-q) * |1+z*past a b x|^(-q) =
        Real.exp (q * zoom a b z / 2) * (1+skew a b z*x)^(-q) := by
  have hm := add_pos ha hb
  have hr := sub_pos.mpr hx.2
  have hl := abs_pos.mpr (center_ne ha hb hz)
  have hp := abs_pos.mpr hu
  have h₁ := div_pos hr hb
  have h₂ := div_pos hm hr
  rw [split ha hb hx hz,input_eq hb,abs_mul,abs_mul,abs_of_pos h₂,abs_of_pos hs,
    zoom,← sq_abs,Real.rpow_def_of_pos hp,Real.rpow_def_of_pos (unit_pos ha hb),
    Real.rpow_def_of_pos hm,Real.rpow_def_of_pos h₁,
    Real.rpow_def_of_pos (mul_pos (mul_pos h₂ hl) hs),Real.rpow_def_of_pos hs]
  rw [unit,Real.log_div hm.ne' (pow_pos hb 2).ne',Real.log_pow,
    Real.log_div hr.ne' hb.ne',Real.log_mul (mul_pos h₂ hl).ne' hs.ne',
    Real.log_mul h₂.ne' hl.ne',Real.log_div hm.ne' hr.ne',
    Real.log_div hp.ne' (pow_pos hl 2).ne',Real.log_pow]
  simp only [← Real.exp_add]
  congr 1
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip
end
