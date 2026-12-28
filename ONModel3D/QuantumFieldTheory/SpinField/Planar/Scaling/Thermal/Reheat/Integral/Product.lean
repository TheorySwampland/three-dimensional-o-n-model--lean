module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Pair
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Integrate the complete pairing envelope against a finite
window measure. Normalization is used only inside the independence
argument and is removed before estimating any magnetic moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {I X : Type} [Fintype I] [MeasurableSpace X] {K : X × X → ℝ}
    {μ : Measure X}

theorem project [IsProbabilityMeasure μ] {i j : I} (hij : i ≠ j) :
    MeasurePreserving (fun x : I → X => (x i,x j)) (Measure.pi (fun _ => μ)) (μ.prod μ) := by
  have h : iIndepFun (fun k : I => fun x : I → X => x k) (Measure.pi (fun _ => μ)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hp (k : I) := measurePreserving_eval (fun _ : I => μ) k
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),?_⟩
  exact ((h.indepFun hij).map_prod_eq_prod_map_map
    (hp i).measurable.aemeasurable (hp j).measurable.aemeasurable).trans
      (congrArg₂ Measure.prod (hp i).map_eq (hp j).map_eq)

variable [LinearOrder I] [Inhabited X]

theorem probability [IsProbabilityMeasure μ] (hK : Measurable K)
    (hi : Integrable K (μ.prod μ)) (s : Finset I) :
    Integrable (pairs K s) (Measure.pi (fun _ => μ)) :=
  integrable hK (fun _ _ hij => (project hij).integrable_comp_of_integrable hi) s

theorem finite [IsFiniteMeasure μ] [NeZero μ] (hK : Measurable K)
    (hi : Integrable K (μ.prod μ)) (s : Finset I) :
    Integrable (pairs K s) (Measure.pi (fun _ => μ)) := by
  let ν : Measure X := (μ Set.univ)⁻¹ • μ
  have hf : (μ Set.univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (NeZero.ne _)
  have hv : Integrable K (ν.prod ν) := by
    unfold ν
    rw [Measure.prod_smul_left,Measure.prod_smul_right]
    exact (hi.smul_measure hf).smul_measure hf
  have he : Measure.pi (fun _ : I => μ) =
      (μ Set.univ) ^ Fintype.card I • Measure.pi (fun _ => ν) := by
    apply Measure.pi_eq
    intro t _
    rw [smul_apply,Measure.pi_pi,smul_eq_mul]
    simp only [ν,smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,← mul_assoc,← mul_pow,
      ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top _ _),one_pow,one_mul]
  rw [he]
  exact (probability hK hv s).smul_measure (ENNReal.pow_ne_top (measure_ne_top _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral
