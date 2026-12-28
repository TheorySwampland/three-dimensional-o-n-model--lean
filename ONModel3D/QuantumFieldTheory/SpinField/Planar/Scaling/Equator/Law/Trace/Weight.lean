module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Taylor
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A jump measure of finite second moment produces a finite positive
averaging measure. Weighting before forming the product allows infinite
jump intensity and does not impose a first moment bound at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace

open Filter MeasureTheory Set

def second (ξ : Measure ℝ) : Measure ℝ := ξ.withDensity fun v => ENNReal.ofReal (v ^ 2)

def segment : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).withDensity fun u => ENNReal.ofReal (1 - u)

def triangle (ξ : Measure ℝ) : Measure ℝ :=
  ((second ξ).prod segment).map fun z => z.2 * z.1

instance segment_finite : IsFiniteMeasure segment := by
  have hi : IntegrableOn (fun u => 1 - u) (Ioc (0 : ℝ) 1) volume :=
    ((continuous_const.sub continuous_id).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  exact isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral

variable {ξ : Measure ℝ}

theorem triangle_finite (hi : Integrable (fun v => v ^ 2) ξ) : IsFiniteMeasure (triangle ξ) := by
  have : IsFiniteMeasure (second ξ) := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  unfold triangle
  infer_instance

private theorem integral_segment (f : ℝ → ℝ) :
    ∫ u, f u ∂segment = ∫ u in (0 : ℝ)..1, (1 - u) * f u := by
  unfold segment
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2), smul_eq_mul]

theorem triangle_formula (hi : Integrable (fun v => v ^ 2) ξ)
    {g : ℝ → ℝ} {B : ℝ} (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ B) (s : ℝ) :
    Integrable (fun v => v ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * g (s + u * v)) ξ ∧
    average (triangle ξ) g s =
      ∫ v, v ^ 2 * (∫ u in (0 : ℝ)..1, (1 - u) * g (s + u * v)) ∂ξ := by
  have : IsFiniteMeasure (second ξ) := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have hf : Integrable (fun z : ℝ × ℝ => g (s + z.2 * z.1)) ((second ξ).prod segment) :=
    (integrable_const B).mono' (by fun_prop) (.of_forall fun _ => hb _)
  have hm : Measurable (fun v : ℝ => ENNReal.ofReal (v ^ 2)) := by fun_prop
  have ht : ∀ᵐ v ∂ξ, ENNReal.ofReal (v ^ 2) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  constructor
  · have h := (integrable_withDensity_iff_integrable_smul' hm ht).mp hf.integral_prod_left
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, integral_segment] using h
  · unfold average triangle
    rw [integral_map (by fun_prop) (by fun_prop), integral_prod _ hf]
    unfold second
    rw [integral_withDensity_eq_integral_toReal_smul hm ht]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, integral_segment]

theorem triangle_mass (hi : Integrable (fun v => v ^ 2) ξ) :
    (triangle ξ).real univ = (∫ v, v ^ 2 ∂ξ) * (1 / 2) := by
  have he : (∫ u in (0 : ℝ)..1, (1 - u)) = 1 / 2 := by
    rw [intervalIntegral.integral_sub (g := fun x : ℝ => x) intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _)]
    norm_num [intervalIntegral.integral_const]
  have h := (triangle_formula hi (g := fun _ => 1) continuous_const
    (B := 1) (fun _ => (norm_one : ‖(1 : ℝ)‖ = 1).le) 0).2
  simpa only [average, integral_const, smul_eq_mul, mul_one, he, integral_mul_const] using h

theorem triangle_nonzero (hi : Integrable (fun v => v ^ 2) ξ)
    (hp : 0 < ∫ v, v ^ 2 ∂ξ) : NeZero (triangle ξ) := by
  have h : 0 < (triangle ξ).real univ := (triangle_mass hi).symm ▸ mul_pos hp (by norm_num)
  exact ⟨fun hz => by simp [hz] at h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace
end
