module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary.Series
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Coupling

/-! Interpretation of a biased current as a circle integral. The
normalized tilted partition function is increasing in the couplings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary

open MeasureTheory StatisticalMechanics PhaseDiagram XY XY.Current
open FixedCenter.Large.Plane
open scoped ComplexConjugate

variable {I E : Type} [Fintype E] (q : E → XY.Charge I) (A b : E → ℝ)

theorem inv_charge (p : XY.Charge I) (x : I → Circle) : (p⁻¹) x = (p x)⁻¹ := rfl

theorem generating_table (x : I → Circle) :
    generating (direction q) (FixedCenter.Five.Angular.rate A b) x =
      tableWeight q A b x := by
  have he (F : C(I → Circle,ℂ)) : NormedSpace.exp F x = Complex.exp (F x) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
      (ContinuousMap.evalCLM ℂ x).continuous F
  rw [generating,he,ContinuousMap.sum_apply,Fintype.sum_prod_type,tableWeight]
  refine congrArg Complex.exp (Finset.sum_congr rfl fun e _ => ?_)
  rw [Fintype.sum_bool, shifted_eq]
  simp only [ContinuousMap.smul_apply,complexTest_apply,Complex.real_smul,
    FixedCenter.Five.Angular.rate,FixedCenter.Five.Angular.bias,
    direction,Bool.false_eq_true,↓reduceIte,inv_charge,
    Circle.coe_inv_eq_conj]
  push_cast
  ring

variable [Fintype I]

theorem total_table (p : XY.Charge I) :
    total q A b p = (∫ x, (p x : ℂ) * tableWeight q A b x ∂XY.product I).re := by
  simp only [total,insertion_apply,complexTest_apply,generating_table]

theorem total_inv (p : XY.Charge I) :
    total q A (-b) p = total q A b p⁻¹ := by
  rw [total_table,total_table,← integral_inv_eq_self
    (fun x => (↑((p⁻¹) x) : ℂ) * tableWeight q A b x)]
  simp only [tableWeight,inv_charge,map_inv,inv_inv,shifted_inv,Pi.neg_apply]

theorem total_one : total q A b 1 = (tablePartition q A b).re := by
  simp [total_table,tablePartition]

theorem total_pos (hA : ∀ e, 0 ≤ A e) : 0 < total q A b 1 := by
  rw [total_one]
  exact (XY.partition_pos q A 1).trans_le (partition_le_table q hA b)

theorem total_weaken {A' : E → ℝ} (hA : ∀ e, 0 ≤ A e) (h : ∀ e, A e ≤ A' e) :
    total q A b 1 / total q A' b 1 ≤
      XY.partition q A 1 / XY.partition q A' 1 := by
  rw [div_le_div_iff₀ (total_pos q A' b (fun e => (hA e).trans (h e))) (XY.partition_pos _ _ _),
    total_one,total_one,mul_comm (XY.partition q A 1)]
  exact (div_le_div_iff₀ (XY.partition_pos _ _ _) (XY.partition_pos _ _ _)).mp
    (Stiffness.Slab.table_ratio_mono q hA h b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary
