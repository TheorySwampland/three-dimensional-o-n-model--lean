module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Hit
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Bayes

/-! The two probability laws at a fixed set of observed spins.
The first samples the pinned values. The second samples the remaining
spins with the finite XY density and those values held fixed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

variable (g : NonGaussian.Bridge.Graph I E) (S : Finset I)

def pins : ProbabilityMeasure (I → Spin 2) :=
  ⟨(LeeYang.prior I 2).withDensity
    (fun ξ => ENNReal.ofReal (fixedVacuum g S ξ 1 / vacuum g 1)), by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp only [ENNReal.ofReal_div_of_pos (vacuum_pos g 1)]
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
      (vacuum_pos g 1)).ne'), average_fixed]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (vacuum_pos g 1)).ne'
      ENNReal.ofReal_ne_top⟩

variable (ξ : I → Spin 2)

def hidden : ProbabilityMeasure (I → Spin 2) :=
  ⟨(LeeYang.prior I 2).withDensity
    (fun η => ENNReal.ofReal (density g 1 (splice S η ξ) / fixedVacuum g S ξ 1)), by
    constructor
    have hc : Continuous (fun η => density g 1 (splice S η ξ)) :=
      (density_cont g).comp (continuous_const.prodMk
        ((continuous_splice S).comp (continuous_id.prodMk continuous_const)))
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        ((hc.div_const _).integrable_of_hasCompactSupport (.of_compactSpace _))
        (Eventually.of_forall fun _ => div_nonneg (density_pos g 1 _).le (fixed_pos g S ξ 1).le),
      integral_div]
    change ENNReal.ofReal (fixedVacuum g S ξ 1 / fixedVacuum g S ξ 1) = 1
    rw [div_self (fixed_pos g S ξ 1).ne', ENNReal.ofReal_one]⟩

theorem integral_hidden (f : (I → Spin 2) → ℝ) :
    (∫ η, f η ∂(hidden g S ξ).toMeasure) =
      (∫ η, f η * density g 1 (splice S η ξ) ∂LeeYang.prior I 2) / fixedVacuum g S ξ 1 := by
  have hc : Continuous (fun η => density g 1 (splice S η ξ)) :=
    (density_cont g).comp (continuous_const.prodMk
      ((continuous_splice S).comp (continuous_id.prodMk continuous_const)))
  change (∫ η, f η ∂(LeeYang.prior I 2).withDensity
    (fun η => ENNReal.ofReal (density g 1 (splice S η ξ) / fixedVacuum g S ξ 1))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (hc.measurable.div_const _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (density_pos g _ _).le (fixed_pos g S ξ _).le),
    smul_eq_mul,mul_comm,mul_div_assoc]

theorem integral_pins (f : (I → Spin 2) → ℝ) :
    (∫ ξ, f ξ ∂(pins g S).toMeasure) =
      (∫ ξ, f ξ * fixedVacuum g S ξ 1 ∂LeeYang.prior I 2) / vacuum g 1 := by
  have hc : Continuous (fun ξ => fixedVacuum g S ξ 1) :=
    (fixed_cont g S).comp (continuous_id.prodMk continuous_const)
  change (∫ ξ, f ξ ∂(LeeYang.prior I 2).withDensity
    (fun ξ => ENNReal.ofReal (fixedVacuum g S ξ 1 / vacuum g 1))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (hc.measurable.div_const _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (fixed_pos g S ξ _).le (vacuum_pos g _).le),
    smul_eq_mul,mul_comm,mul_div_assoc]

theorem hidden_read (f : (I → Spin 2) → ℝ) :
    (∫ η, f (splice S η ξ) ∂(hidden g S ξ).toMeasure) = fixedMean g S ξ f :=
  integral_hidden g S ξ _

theorem pins_read {f : (I → Spin 2) → ℝ} (hf : Continuous f) :
    (∫ ξ, fixedMean g S ξ f ∂(pins g S).toMeasure) =
      (∫ η, f η * density g 1 η ∂LeeYang.prior I 2) / vacuum g 1 := by
  rw [integral_pins, ← integral_moment g S hf]
  simp only [fixedMean,div_mul_cancel₀ _ (fixed_pos g S _ _).ne']

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
