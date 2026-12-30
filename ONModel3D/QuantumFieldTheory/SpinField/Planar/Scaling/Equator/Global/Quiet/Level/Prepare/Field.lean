module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Wave
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The first component of the field read by a test, in the unit of its
two-point function. The mean square is the energy of the test in the power
kernel. A nonnegative window has square exponential moments at the scale of
its energy, with constants that do not depend on anything else. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Set
open Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open scoped Topology ENNReal

variable {μ : FieldLaw 2} {c Δ : ℝ} {f g : RealTest}

/-- The field read by a test. -/
def value (c : ℝ) (f : RealTest) (ω : Field 2) : ℝ := (c • ω) (componentTest 0 f)

theorem value_measurable (c : ℝ) (f : RealTest) : Measurable (value c f) :=
  ((continuous_eval_const _).comp (continuous_const_smul c)).measurable

theorem value_sub (c : ℝ) (f g : RealTest) (ω : Field 2) :
    value c (f - g) ω = value c f ω - value c g ω := by
  rw [value, value, value, ← map_sub]
  congr 1
  exact map_sub _ _ _

theorem value_smul (c r : ℝ) (f : RealTest) (ω : Field 2) :
    value c (r • f) ω = r * value c f ω := by
  rw [value, value, ← smul_eq_mul, ← map_smul]
  congr 1
  exact map_smul _ _ _

theorem value_sum {ι : Type*} (c : ℝ) (s : Finset ι) (f : ι → RealTest) (ω : Field 2) :
    value c (∑ i ∈ s, f i) ω = ∑ i ∈ s, value c (f i) ω := by
  simp only [value, ← map_sum]
  congr 1
  exact map_sum (SchwartzMap.postcompCLM (𝕜 := ℝ)
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))) _ _

/-- The energy of a density in the power kernel. -/
def energy (Δ : ℝ) (f : Point 2 → ℝ) : ℝ :=
  ∫ x : Point 2 × Point 2, Collision.powerKernel Δ x.1 x.2 * f x.1 * f x.2

theorem powerKernel_nonneg (Δ : ℝ) (x y : Point 2) : 0 ≤ Collision.powerKernel Δ x y :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

/-- The energy grows with the absolute value of the density. -/
theorem energy_mono {f F : Point 2 → ℝ} (h : ∀ x, |f x| ≤ F x)
    (hF : Integrable fun x : Point 2 × Point 2 => Collision.powerKernel Δ x.1 x.2 * F x.1 * F x.2) :
    energy Δ f ≤ energy Δ F := by
  have hp (x : Point 2 × Point 2) : Collision.powerKernel Δ x.1 x.2 * f x.1 * f x.2 ≤
      Collision.powerKernel Δ x.1 x.2 * F x.1 * F x.2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (powerKernel_nonneg _ _ _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h _) (powerKernel_nonneg _ _ _)) (h _) (abs_nonneg _)
      (mul_nonneg (powerKernel_nonneg _ _ _) ((abs_nonneg _).trans (h _)))
  by_cases hf : Integrable fun x : Point 2 × Point 2 =>
      Collision.powerKernel Δ x.1 x.2 * f x.1 * f x.2
  · exact integral_mono hf hF hp
  · rw [energy, integral_undef hf]
    exact integral_nonneg fun x => mul_nonneg (mul_nonneg (powerKernel_nonneg _ _ _)
      ((abs_nonneg _).trans (h _))) ((abs_nonneg _).trans (h _))

variable (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)

include hu in
theorem value_integrable (f g : RealTest) :
    Integrable (fun ω => value c f ω * value c g ω) μ.toMeasure :=
  (Sphere.scale_law μ c).integrable_comp_of_integrable (hu 0 0 f g).2.1

include hu in
theorem value_mem (f : RealTest) : MemLp (value c f) 2 μ.toMeasure := by
  rw [memLp_two_iff_integrable_sq (value_measurable c f).aestronglyMeasurable]
  simp only [sq]
  exact value_integrable hu f f

include hu in
theorem value_sq (f : RealTest) : (∫ ω, value c f ω^2 ∂μ.toMeasure) = energy Δ f := by
  have hi := hu 0 0 f f
  simp only [ite_true] at hi
  refine Eq.trans ?_ hi.2.2
  have h := hi.2.1.aestronglyMeasurable
  rw [ProbabilityMeasure.toMeasure_map] at h ⊢
  erw [integral_map (Sphere.scale_law μ c).measurable.aemeasurable h]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  exact sq _

include hu in
theorem energy_nonneg (f : RealTest) : 0 ≤ energy Δ f := by
  rw [← value_sq hu f]
  exact integral_nonneg fun _ => sq_nonneg _

/-- The rate of the square exponential moment. -/
def rate : ℝ := Signal.rate 2

theorem rate_pos : 0 < rate := Signal.rate_pos 2

variable (hm : FirstZero.RegularLaw (μ.map fun ω => c • ω))

include hu hm in
/-- A window is tame at the scale of its energy. -/
theorem window_tame {σ : ℝ} (hσ : 0 < σ) (hf : Collision.Window f) (he : energy Δ f ≤ σ^2) :
    Tame μ.toMeasure rate σ (value c f) := by
  let q : RealTest := σ⁻¹ • f
  have hq : Collision.Window q :=
    ⟨hf.1.smul_left (f := fun _ => σ⁻¹),fun x => mul_nonneg (inv_pos.mpr hσ).le (hf.2 x)⟩
  have hv (ω : Field 2) : (c • ω) (componentTest 0 q) = value c f ω / σ := by
    rw [show (c • ω) (componentTest 0 q) = value c q ω from rfl, value_smul, div_eq_inv_mul]
  have hsq (i : Fin 2) : (∫ ω, ω (componentTest i q) * ω (componentTest i q)
      ∂(μ.map fun ω => c • ω).toMeasure) ≤ 1 := by
    have hi := hu i i q q
    simp only [ite_true] at hi
    rw [hi.2.2]
    have hs : (∫ x : Point 2 × Point 2, Critical.Interaction.radius (x.1-x.2) ^ (-2*Δ) * q x.1 * q x.2) =
        (σ⁻¹)^2 * energy Δ f := by
      rw [energy, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      change _ * (σ⁻¹ * f x.1) * (σ⁻¹ * f x.2) = _ * (_ * _ * _)
      rw [Collision.powerKernel]
      ring
    rw [hs, inv_pow, inv_mul_le_iff₀ (pow_pos hσ 2), mul_one]
    exact he
  have hcov : (Collision.moment (μ.map fun ω => c • ω) [q] [q]).re ≤ 2 := by
    have hi : Integrable (fun ω => magnetic ω q * starRingEnd ℂ (magnetic ω q))
        (μ.map fun ω => c • ω).toMeasure := by
      simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
        Collision.integrable_word hm.products [q] [q]
    have hparts (ω : Field 2) : (magnetic ω q * starRingEnd ℂ (magnetic ω q)).re =
        ω (componentTest 0 q) * ω (componentTest 0 q) +
          ω (componentTest 1 q) * ω (componentTest 1 q) := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_apply]
      simp [magnetic, Complex.mul_re, Complex.mul_im]
    rw [Collision.moment_singleton]
    refine (integral_re hi).symm.le.trans ?_
    change (∫ ω, (magnetic ω q * starRingEnd ℂ (magnetic ω q)).re
      ∂(μ.map fun ω => c • ω).toMeasure) ≤ _
    simp only [hparts]
    refine (integral_add (hu 0 0 q q).2.1 (hu 1 1 q q).2.1).le.trans ?_
    linarith only [hsq 0,hsq 1]
  have h := Stress.Shear.Net.Law.controlled_window hm hq zero_le_two hcov 0
  rw [max_self] at h
  have hmp := Sphere.scale_law μ c
  have h₁ := h.integrable_exp
  have h₂ := h.exp
  rw [ProbabilityMeasure.toMeasure_map] at h₁ h₂
  erw [integral_map hmp.measurable.aemeasurable h₁.aestronglyMeasurable] at h₂
  have h₃ := hmp.integrable_comp_of_integrable h.integrable_exp
  refine ⟨(value_measurable c f).aestronglyMeasurable,?_,?_⟩
  · refine h₃.congr (.of_forall fun ω => ?_)
    exact congrArg (fun y => Real.exp (rate * y^2)) (hv ω)
  · refine (integral_congr_ae (.of_forall fun ω => ?_)).le.trans h₂
    exact congrArg (fun y => Real.exp (rate * y^2)) (hv ω).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
