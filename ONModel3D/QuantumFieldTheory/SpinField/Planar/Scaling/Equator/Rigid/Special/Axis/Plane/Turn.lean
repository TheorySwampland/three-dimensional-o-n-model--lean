module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The real two-tip fractional linear map acts by a contraction
independent of the interior exponential and the distance between tips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane

open MeasureTheory Complex Spectral
open scoped Topology

def turn (a b : ℝ) (w : ℂ) := (b*w - a)/(1+w)

def factor (q : ℝ) (w : ℂ) :=
  ((-I) ^ (-(q:ℂ)))⁻¹ * (-I*(1+w)) ^ (-(q:ℂ))

theorem unit (q : ℝ) : ‖((-I) ^ (-(q:ℂ)))⁻¹‖ = 1 := by
  rw [norm_inv,← ofReal_neg,norm_cpow_real,norm_neg,norm_I,Real.one_rpow,inv_one]

private theorem turn_eq {a b : ℝ} {w : ℂ} (hw : 0 < w.im) :
    ((a+b:ℝ):ℂ) * (-I*(1+w))⁻¹ - I*b = -I*turn a b w := by
  have h : 1+w ≠ 0 := fun e => hw.ne (by simpa using (congrArg im e).symm)
  rw [turn,ofReal_add,show (-I*(1+w))⁻¹ = I/(1+w) by
    rw [mul_inv,inv_neg,inv_I,neg_neg,div_eq_mul_inv]]
  field_simp
  ring

theorem transport {a b q : ℝ} (hq : 0 < q) (ha : 0 < a+b) :
    ∃ T : H q →L[ℂ] H q, ‖T‖ ≤ 1 ∧ ∀ w : ℂ, 0 < w.im →
      T (wave q (-I*w)) = factor q w • (↑((a+b)^(q/2)) : ℂ) • wave q (-I*turn a b w) := by
  obtain ⟨U,hu,hU⟩ := inversion hq
  let D := dilation q (a+b) ha
  let V := (phase q b).toContinuousLinearMap.comp (D.toContinuousLinearMap.comp
    (U.comp (phase q 1).toContinuousLinearMap))
  let T := ((-I) ^ (-(q:ℂ)))⁻¹ • V
  refine ⟨T,ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_,?_⟩
  · intro x
    change ‖((-I) ^ (-(q:ℂ)))⁻¹ • phase q b (D (U (phase q 1 x)))‖ ≤ _
    rw [norm_smul,unit,one_mul,LinearIsometry.norm_map,LinearIsometry.norm_map]
    exact (U.le_of_opNorm_le hu _).trans_eq (by rw [LinearIsometry.norm_map])
  intro w hw
  have h₁ : 0 < (-I*w).re := by simpa using hw
  have h₂ : 0 < (-I*(1+w)).re := by simpa using hw
  have h₃ : 0 < (((a+b:ℝ):ℂ) * (-I*(1+w))⁻¹).re := by
    rw [re_ofReal_mul]
    exact mul_pos ha (positive_inv h₂)
  change ((-I) ^ (-(q:ℂ)))⁻¹ • phase q b (D (U (phase q 1 (wave q (-I*w))))) = _
  rw [phase_wave hq h₁,ofReal_one,show -I * w - I * 1 = -I*(1+w) by ring,hU _ h₂,
    map_smul,show D = dilation q (a+b) ha from rfl,dilation_wave hq (positive_inv h₂) ha,
    map_smul,map_smul,phase_wave hq h₃,turn_eq hw,smul_smul,factor]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane
end
