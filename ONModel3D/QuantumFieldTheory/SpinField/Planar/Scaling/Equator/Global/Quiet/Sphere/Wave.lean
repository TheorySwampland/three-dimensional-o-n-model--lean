module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Exponential
import Mathlib.Tactic.Linarith

/-! Uniform quadratic tails for finite magnetic cutoffs pass to their
hemisphere limit. The exponential of every finite real source belongs
to the complex future space used in the reflection form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Filter MeasureTheory Real Set
open Recovery.Plane (future futureSpace)
open Recovery.Strong.Magnetic (info)
open scoped Topology ENNReal

variable {μ : FieldLaw 2} {c Δ : ℝ}

theorem half_quadratic (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun ω => c • ω)) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun ω => exp (a * (half hu ω)^2)) μ.toMeasure := by
  obtain ⟨a,B,ha,hB⟩ := exponential hu hm hΔ
  obtain ⟨j,_,hj⟩ := half_ae hu hΔ
  let f := fun n ω => exp (a * read c Δ (j n) ω ^ 2)
  have he (n : ℕ) : Integrable (f n) μ.toMeasure ∧ (∫ ω, f n ω ∂μ.toMeasure) ≤ B := by
    obtain ⟨hi,hb⟩ := hB (j n)
    refine ⟨(scale_law μ c).integrable_comp_of_integrable hi,?_⟩
    rw [ProbabilityMeasure.toMeasure_map] at hi hb
    erw [integral_map (scale_law μ c).measurable.aemeasurable hi.aestronglyMeasurable] at hb
    exact hb
  have hf := lintegral_liminf_le' (μ := μ.toMeasure) (u := atTop)
    (f := fun n ω => ‖f n ω‖ₑ) (fun n => (he n).1.aestronglyMeasurable.eNorm)
  have hx := (Lp.stronglyMeasurable (half hu)).measurable
  refine ⟨a,ha,Measurable.aestronglyMeasurable (by fun_prop),
    lt_of_le_of_lt ?_ (show ENNReal.ofReal B < ⊤ from ENNReal.ofReal_lt_top)⟩
  refine le_trans (lintegral_congr_ae ?_).le (hf.trans ?_)
  · filter_upwards [hj] with ω hw
    exact ((hw.pow 2).const_mul a).rexp.eNorm.liminf_eq.symm
  refine liminf_le_of_frequently_le' (.of_forall fun n => ?_)
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (he n).1]
  simp only [Real.norm_eq_abs, f, Real.abs_exp]
  exact ENNReal.ofReal_le_ofReal (he n).2

variable (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun ω => c • ω)) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))

include hm hΔ in
theorem half_laplace (T : ℝ) :
    MemLp (fun ω => exp (T * half hu ω)) 2 μ.toMeasure := by
  have hx := (Lp.stronglyMeasurable (half hu)).measurable
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  obtain ⟨a,ha,hi⟩ := half_quadratic hu hm hΔ
  refine (hi.mul_const (exp (T^2/a))).mono' (by fun_prop) (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq,← exp_add,← exp_add,exp_le_exp]
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_add a (a * _),mul_div_cancel₀ _ ha.ne']
  nlinarith only [sq_nonneg (a * half hu ω - T)]

def wave (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun ω => c • ω)) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (T : ℝ) : Lp ℂ 2 μ.toMeasure :=
  (half_laplace hu hm hΔ T).ofReal.toLp _

theorem wave_ae (T : ℝ) :
    ⇑(wave hu hm hΔ T) =ᵐ[μ.toMeasure] fun ω => (exp (T * half hu ω) : ℂ) :=
  (half_laplace hu hm hΔ T).ofReal.coeFn_toLp

theorem wave_future (T : ℝ) : wave hu hm hΔ T ∈ futureSpace μ := by
  obtain ⟨F,hF,h⟩ := half_future hu hΔ
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨fun ω => (exp (T * F ω) : ℂ), ?_, ?_⟩
  · exact Complex.continuous_ofReal.comp_stronglyMeasurable
      (Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.mul hF))
  filter_upwards [wave_ae hu hm hΔ T, h] with ω hv he
  rw [hv, he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
