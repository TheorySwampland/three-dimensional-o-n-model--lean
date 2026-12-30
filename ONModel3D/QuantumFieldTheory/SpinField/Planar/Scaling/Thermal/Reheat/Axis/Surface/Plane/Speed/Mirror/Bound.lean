module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Bound.Conditional
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Bound

/-! Reflection across a coordinate cut and the square of the associated conditional mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper mirror reindex)
open scoped ComplexConjugate ComplexInnerProductSpace

open Recovery.Plane.Sheet.Mirror (reflection half mean reflection_read condExp_parts)

variable (β : Band)
local notation "ρ" => (XY.freeState β)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)

variable {j : Fin 3} {m : ℤ} {F Z : Config → ℂ}

theorem reflection_preserving (j : Fin 3) (m : ℤ) :
    MeasurePreserving (reflection j m) μ μ :=
  Stiffness.Markov.mirror_preserving (positive β) (phase β) j m

theorem mean_half {b : Bool}
    (hZ : Integrable Z μ) (hm : Measurable[observed 2 (half (!b) j m)] Z) :
    μ[Z | observed 2 (half b j m)] =ᵐ[μ] mean ρ j m Z := by
  have hre := (Complex.continuous_re.measurable.comp hm).stronglyMeasurable
  have him := (Complex.continuous_im.measurable.comp hm).stronglyMeasurable
  have hR := Complex.reCLM.integrable_comp hZ
  have hI := Complex.imCLM.integrable_comp hZ
  cases b
  · exact condExp_parts hZ hZ
      (Stiffness.Markov.given_lower (positive β) (phase β) j m hR hre)
      (Stiffness.Markov.given_lower (positive β) (phase β) j m hI him)
  · exact condExp_parts hZ hZ
      (Stiffness.Markov.given_upper (positive β) (phase β) j m hR hre)
      (Stiffness.Markov.given_upper (positive β) (phase β) j m hI him)

theorem mean_reflection
    (hZ : Integrable Z μ) : mean ρ j m (Z ∘ reflection j m) =ᵐ[μ] mean ρ j m Z := by
  refine condExp_parts ((reflection_preserving β j m).integrable_comp_of_integrable hZ) hZ ?_ ?_
  · exact Stiffness.Markov.given_mirror (positive β) (phase β)
      (Complex.reCLM.integrable_comp hZ)
  · exact Stiffness.Markov.given_mirror (positive β) (phase β)
      (Complex.imCLM.integrable_comp hZ)

/-- An opposite-side test pairs with the conditional mean over the mirror plane. -/
theorem integral_mean {b : Bool}
    (hF : MemLp F 2 μ) (hFm : Measurable[observed 2 (half b j m)] F)
    (hZ : MemLp Z 2 μ) (hZm : Measurable[observed 2 (half (!b) j m)] Z) :
    (∫ σ, F σ * Z σ ∂μ) = ∫ σ, F σ * mean ρ j m Z σ ∂μ := by
  refine (integral_condExp (observed_le 2 (half b j m))).symm.trans (integral_congr_ae ?_)
  refine (condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
    hFm.stronglyMeasurable (hF.integrable_mul hZ) (hZ.integrable one_le_two)).trans ?_
  filter_upwards [mean_half β (hZ.integrable one_le_two) hZm] with σ hσ
  exact congrArg (F σ * ·) hσ

theorem reflected_square {b : Bool}
    (hZ : MemLp Z 2 μ) (hZm : Measurable[observed 2 (half (!b) j m)] Z) :
    (∫ σ, Z σ * conj (Z (reflection j m σ)) ∂μ) =
      ((∫ σ, ‖mean ρ j m Z σ‖^2 ∂μ : ℝ) : ℂ) := by
  let P := mean ρ j m Z
  let B : Config → ℂ := fun σ => conj (Z (reflection j m σ))
  have hR := hZ.comp_measurePreserving (reflection_preserving β j m)
  have hB : MemLp B 2 μ :=
    hR.continuousLinearMap_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hBm : Measurable[observed 2 (half b j m)] B :=
    Complex.continuous_conj.measurable.comp (reflection_read hZm)
  have hP : MemLp P 2 μ := hZ.condExp one_le_two
  have hPm : StronglyMeasurable[observed 2 (Stiffness.Markov.level j m)] P := stronglyMeasurable_condExp
  have he : μ[B | observed 2 (Stiffness.Markov.level j m)] =ᵐ[μ] fun σ => conj (P σ) := by
    refine (((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_condExp_comm (m := observed 2 (Stiffness.Markov.level j m))
      (hR.integrable one_le_two)).symm).trans ?_
    filter_upwards [mean_reflection β (j := j) (m := m) (hZ.integrable one_le_two)] with σ hσ
    exact congrArg conj hσ
  calc
    _ = ∫ σ, B σ * Z σ ∂μ := by simp only [B,mul_comm]
    _ = ∫ σ, B σ * P σ ∂μ := integral_mean β hB hBm hZ hZm
    _ = ∫ σ, conj (P σ) * P σ ∂μ := by
      refine (integral_condExp (observed_le 2 (Stiffness.Markov.level j m))).symm.trans (integral_congr_ae ?_)
      refine (condExp_bilin_of_stronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
        hPm (hB.integrable_mul hP) (hB.integrable one_le_two)).trans ?_
      filter_upwards [he] with σ hσ
      exact congrArg (· * P σ) hσ
    _ = _ := by
      rw [← integral_complex_ofReal (f := fun σ => ‖P σ‖^2)]
      exact integral_congr_ae (.of_forall fun σ => by
        simpa only [← Complex.ofReal_pow] using Complex.conj_mul' (P σ))

theorem cauchy_half {b : Bool}
    (hF : MemLp F 2 μ) (hZ : MemLp Z 2 μ)
    (hFm : Measurable[observed 2 (half b j m)] F)
    (hZm : Measurable[observed 2 (half (!b) j m)] Z) :
    ‖∫ σ, F σ * Z σ ∂μ‖^2 ≤ (∫ σ, ‖F σ‖^2 ∂μ) *
      ‖∫ σ, Z σ * conj (Z (reflection j m σ)) ∂μ‖ := by
  rw [integral_mean β hF hFm hZ hZm, reflected_square β hZ hZm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact Recovery.Plane.Sheet.Mirror.integral_product_sq hF (hZ.condExp one_le_two)

theorem norm_le_of_reflected_le_one {b : Bool}
    (hF : MemLp F 2 μ) (hZ : MemLp Z 2 μ)
    (hFm : Measurable[observed 2 (half b j m)] F)
    (hZm : Measurable[observed 2 (half (!b) j m)] Z)
    (hunit : ‖∫ σ, Z σ * conj (Z (reflection j m σ)) ∂μ‖ ≤ 1) :
    ‖∫ σ, F σ * Z σ ∂μ‖ ≤ Real.sqrt (∫ σ, ‖F σ‖^2 ∂μ) := by
  apply Real.le_sqrt_of_sq_le
  exact (cauchy_half β hF hZ hFm hZm).trans
    (mul_le_of_le_one_right (integral_nonneg fun _ => sq_nonneg _) hunit)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror
end
