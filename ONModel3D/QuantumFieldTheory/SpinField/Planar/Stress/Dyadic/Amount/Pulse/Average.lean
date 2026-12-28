module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Split
public import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
public import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-! Conditioned relative entropy is unchanged when the data are represented by a sufficient statistic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

variable {X Y T : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T]
    [MeasurableSpace.CountablyGenerated Y]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]

open scoped Classical in
theorem measurable_kl :
    Measurable (fun x => klDiv (κ x) (η x)) := by
  have he (x : X) : klDiv (κ x) (η x) =
      if κ x ≪ η x then ∫⁻ y, ENNReal.ofReal (klFun (κ.rnDeriv η x y).toReal) ∂η x else ∞ := by
    rw [klDiv_eq_lintegral_klFun]
    split
    · refine lintegral_congr_ae ?_
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
      rw [hy]
    · rfl
  simp_rw [he]
  refine Measurable.ite (Kernel.measurableSet_absolutelyContinuous κ η) ?_ measurable_const
  exact Measurable.lintegral_kernel_prod_right' (κ := η)
    (f := fun p => ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal))
    ((measurable_klFun.comp (κ.measurable_rnDeriv η).ennreal_toReal).ennreal_ofReal)

theorem kl_integral (μ : Measure X) [IsFiniteMeasure μ] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  by_cases h : μ ⊗ₘ κ ≪ μ ⊗ₘ η
  · rw [klDiv_eq_lintegral_klFun_of_ac h, Measure.lintegral_compProd (by fun_prop)]
    have hr := rnDeriv_measure_compProd_right μ κ η
    refine lintegral_congr_ae ?_
    filter_upwards [h.kernel_of_compProd, Measure.ae_ae_of_ae_compProd hr] with x hx hx'
    rw [klDiv_eq_lintegral_klFun_of_ac hx]
    refine lintegral_congr_ae ?_
    filter_upwards [hx', Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)]
      with y hy he
    simp only [hy,he]
  rw [klDiv_of_not_ac h]
  symm
  by_contra hn
  refine h (Measure.absolutelyContinuous_compProd_right_iff.mpr ?_)
  filter_upwards [ae_lt_top (measurable_kl κ η) hn] with x hx
  exact (klDiv_ne_top_iff.mp hx.ne).1

theorem pullback (μ : Measure T) [IsFiniteMeasure μ] {f : T → X} (hf : Measurable f) :
    klDiv (μ ⊗ₘ κ.comap f hf) (μ ⊗ₘ η.comap f hf) =
      klDiv (μ.map f ⊗ₘ κ) (μ.map f ⊗ₘ η) := by
  rw [kl_integral, kl_integral, lintegral_map (measurable_kl κ η) hf]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
