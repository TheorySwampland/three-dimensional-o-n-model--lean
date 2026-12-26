module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Radial
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Polar coordinates with a normalized Haar phase, in both directions
as measure-preserving maps. The inverse is immaterial at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal

open MeasureTheory ProbabilityTheory PhaseDiagram
open scoped ComplexConjugate ENNReal NNReal

variable {v s β : ℝ}

open Set QuantumFieldTheory.SpinField.Critical.Charge

theorem continuous_polar : Continuous polar := by
  unfold polar
  fun_prop

theorem polar_preserving : MeasurePreserving polar (radial.prod XY.uniform) volume := by
  let μ := (volume : Measure (SpinSpace 2)).toSphere.prod (Measure.volumeIoiPow 1)
  let p : Spin 2 × Ioi (0:ℝ) → ℝ × Circle := Prod.swap ∘ Prod.map XY.point Subtype.val
  have hp : MeasurePreserving p μ (radial.prod XY.uniform) := by
    have h := area_preserving.prod radius_preserving
    refine ⟨measurable_swap.comp h.measurable, ?_⟩
    rw [show p = Prod.swap ∘ Prod.map XY.point Subtype.val by rfl,
      ← Measure.map_map measurable_swap h.measurable, h.map_eq, Measure.prod_swap,
      Measure.prod_smul_right, radial_eq, Measure.prod_smul_left]
  have he : polar ∘ p = XY.complexCoord ∘ radialPair := by
    funext x
    simp only [Function.comp_apply, p, polar, Prod.fst_swap, Prod.snd_swap, Prod.map_fst,
      Prod.map_snd, radialPair, map_smul, Complex.real_smul]
    rfl
  refine ⟨continuous_polar.measurable, ?_⟩
  rw [← hp.map_eq, Measure.map_map continuous_polar.measurable hp.measurable, he,
    ← Measure.map_map XY.complexCoord.continuous.measurable continuous_radialPair.measurable,
    map_radialPair, XY.complexCoord.measurePreserving.map_eq]

def parts (z : ℂ) := (‖z‖, Circle.exp (Complex.arg z))

theorem measurable_parts : Measurable parts :=
  measurable_norm.prodMk (Circle.exp.continuous.measurable.comp Complex.measurable_arg)

theorem polar_parts (z : ℂ) : polar (parts z) = z := by
  rw [parts, polar, Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem parts_polar (p : ℝ × Circle) (hp : 0 < p.1) : parts (polar p) = p := by
  simp only [parts, polar, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le,
    Circle.norm_coe, mul_one, Complex.arg_ofReal_mul hp, Circle.exp_arg]

theorem ae_parts_polar : parts ∘ polar =ᵐ[radial.prod XY.uniform] id := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae radial_pos] with p hp
  exact parts_polar p hp

theorem parts_preserving : MeasurePreserving parts volume (radial.prod XY.uniform) := by
  refine ⟨measurable_parts, ?_⟩
  rw [← polar_preserving.map_eq, Measure.map_map measurable_parts continuous_polar.measurable,
    Measure.map_congr ae_parts_polar, Measure.map_id]

theorem norm_preserving : MeasurePreserving (norm : ℂ → ℝ) volume radial :=
  measurePreserving_fst.comp parts_preserving

variable {E : Type*} [NormedAddCommGroup E]

theorem integrable_polar_iff (f : ℂ → E) :
    Integrable (f ∘ polar) (radial.prod XY.uniform) ↔ Integrable f := by
  refine ⟨fun h => ?_, polar_preserving.integrable_comp_of_integrable⟩
  simpa only [Function.comp_def, polar_parts] using
    parts_preserving.integrable_comp_of_integrable h

theorem integrable_parts_iff (f : ℝ × Circle → E) :
    Integrable (f ∘ parts) ↔ Integrable f (radial.prod XY.uniform) := by
  refine ⟨fun h => ?_, parts_preserving.integrable_comp_of_integrable⟩
  exact (polar_preserving.integrable_comp_of_integrable h).congr
    (ae_parts_polar.mono fun _ h => congrArg f h)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal
end
