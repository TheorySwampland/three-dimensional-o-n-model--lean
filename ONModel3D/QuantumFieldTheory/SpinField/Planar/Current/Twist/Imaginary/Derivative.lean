module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary.Table
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Differentiate the logarithmic fugacities on the finite circle
graph. The current insertion is a continuous real linear functional
on the Banach algebra of continuous functions on the torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary

open StatisticalMechanics PhaseDiagram XY XY.Current

variable {I E : Type} [Fintype E] (q : E → XY.Charge I) (A : E → ℝ)

def exponent (b : E → ℝ) : C(I → Circle,ℂ) :=
  ∑ e, ((A e / 2 * Real.exp (-b e)) • complexTest (q e) +
    (A e / 2 * Real.exp (b e)) • complexTest ((q e)⁻¹))

theorem exp_exponent (b : E → ℝ) :
    NormedSpace.exp (exponent q A b) =
      generating (direction q) (FixedCenter.Five.Angular.rate A b) := by
  rw [generating,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,exponent,FixedCenter.Five.Angular.rate,
    FixedCenter.Five.Angular.bias,direction,Bool.false_eq_true,↓reduceIte]

variable {b : ℝ → E → ℝ} {d : E → ℝ} {t : ℝ}

theorem deriv_exponent (hb : ∀ e, HasDerivAt (fun s => b s e) (d e) t) :
    HasDerivAt (fun s => exponent q A (b s))
      (∑ e, ((A e / 2 * (Real.exp (-b t e) * -d e)) • complexTest (q e) +
        (A e / 2 * (Real.exp (b t e) * d e)) • complexTest ((q e)⁻¹))) t := by
  exact HasDerivAt.fun_sum fun e _ =>
    ((((hb e).neg.exp.const_mul (A e / 2)).smul_const (complexTest (q e))).add
      (((hb e).exp.const_mul (A e / 2)).smul_const (complexTest ((q e)⁻¹))))

variable [Fintype I]

theorem insert_mul (p : XY.Charge I) (F : C(I → Circle,ℂ)) :
    insertion 1 (F * complexTest p) = insertion p F := by
  simp [insertion_apply,complexTest_apply,mul_comm]

theorem deriv_total (hb : ∀ e, HasDerivAt (fun s => b s e) (d e) t) :
    HasDerivAt (fun s => total q A (b s) 1)
      (∑ e, d e * (A e / 2 * (Real.exp (b t e) * total q A (b t) ((q e)⁻¹) -
        Real.exp (-b t e) * total q A (b t) (q e)))) t := by
  have h := (hasFDerivAt_exp (𝕂 := ℝ)).comp_hasDerivAt t (deriv_exponent q A hb)
  have h' := (insertion (1 : XY.Charge I)).hasFDerivAt.comp_hasDerivAt t h
  simp only [Function.comp_def,exp_exponent,smul_apply,
    one_apply_eq_self,smul_eq_mul] at h'
  refine h'.congr_deriv ?_
  rw [Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_add,mul_smul_comm,mul_smul_comm,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,insert_mul,insert_mul]
  unfold total
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary
end
