module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Averaging over independent Gaussian noises turns every bounded table
function of compact support into a superposition of plane waves. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice

open MeasureTheory ProbabilityTheory Filter

variable {κ : Type*} [Fintype κ]

/-- Independent standard noises. -/
abbrev normal (κ : Type*) [Fintype κ] : Measure (κ → ℝ) := Measure.pi fun _ => gaussianReal 0 1

private def bell (y : κ → ℝ) : ℝ := ∏ u, gaussianPDFReal 0 1 (y u)

private theorem bell_nonneg (y : κ → ℝ) : 0 ≤ bell y :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

private theorem bell_measurable : Measurable (bell (κ := κ)) :=
  Finset.measurable_prod _ fun u _ => (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply u)

private theorem bell_integrable : Integrable (bell (κ := κ)) :=
  Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 1

private theorem normal_density : normal κ = volume.withDensity fun y => ENNReal.ofReal (bell y) := by
  refine Measure.pi_eq fun s hs => ?_
  have hp := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hp,← ofReal_integral_eq_lintegral_ofReal bell_integrable.integrableOn
    (.of_forall bell_nonneg),← integral_indicator hp]
  have he (y : κ → ℝ) : (Set.univ.pi s).indicator bell y =
      ∏ u, (s u).indicator (gaussianPDFReal 0 1) (y u) := by
    by_cases hy : y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hy]
      exact Finset.prod_congr rfl fun u _ => (Set.indicator_of_mem (hy u (Set.mem_univ u)) _).symm
    · rw [Set.indicator_of_notMem hy]
      obtain ⟨u,hu⟩ : ∃ u, y u ∉ s u := by simpa [Set.mem_univ_pi] using hy
      exact (Finset.prod_eq_zero (Finset.mem_univ u) (Set.indicator_of_notMem hu _)).symm
  simp only [he]
  rw [integral_fintype_prod_volume_eq_prod,ENNReal.ofReal_prod_of_nonneg fun u _ =>
    integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [integral_indicator (hs u),gaussianReal_apply_eq_integral 0 one_ne_zero]

private theorem line_wave (z : ℝ) : (gaussianPDFReal 0 1 z : ℂ) =
    (((√(2*Real.pi))⁻¹ : ℝ) : ℂ) * ∫ θ, Complex.exp (Complex.I * (θ*z : ℝ)) ∂gaussianReal 0 1 := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) z
  rw [charFun_apply_real] at h
  have he : (∫ θ, Complex.exp (Complex.I * (θ*z : ℝ)) ∂gaussianReal 0 1) =
      ∫ θ : ℝ, Complex.exp (z * θ * Complex.I) ∂gaussianReal 0 1 := by
    refine integral_congr_ae (.of_forall fun θ => ?_)
    dsimp only
    congr 1
    push_cast
    ring
  rw [he,h,gaussianPDFReal]
  push_cast
  congr 2
  · simp
  · ring

/-- The normalization of the waves. -/
@[expose] def unit (κ : Type*) [Fintype κ] : ℝ := ((√(2*Real.pi))⁻¹)^Fintype.card κ

theorem unit_bound : 0 ≤ unit κ ∧ unit κ ≤ 1 := by
  have h : 1 ≤ √(2*Real.pi) := by
    rw [Real.one_le_sqrt]
    linarith only [Real.pi_gt_three]
  exact ⟨by unfold unit; positivity,pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h)⟩

private theorem bell_wave (z : κ → ℝ) : (bell z : ℂ) =
    unit κ * ∫ θ, Complex.exp (Complex.I * (∑ u, θ u * z u : ℝ)) ∂normal κ := by
  have he (θ : κ → ℝ) : Complex.exp (Complex.I * (∑ u, θ u * z u : ℝ)) =
      ∏ u, Complex.exp (Complex.I * (θ u * z u : ℝ)) := by
    rw [← Complex.exp_sum,Complex.ofReal_sum,Finset.mul_sum]
  simp only [he]
  rw [integral_fintype_prod_eq_prod (fun u (t : ℝ) => Complex.exp (Complex.I * (t * z u : ℝ))),
    bell,Complex.ofReal_prod]
  simp only [line_wave,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,unit,
    Complex.ofReal_pow]

/-- The noise average as an integral of plane waves over the table values. -/
theorem average_wave (g : (κ → ℝ) → ℝ) (x : κ → ℝ) :
    ((∫ ξ, g (x+ξ) ∂normal κ : ℝ) : ℂ) = ∫ y, (g y * unit κ : ℝ) *
      ∫ θ, Complex.exp (Complex.I * (∑ u, θ u * (y u - x u) : ℝ)) ∂normal κ := by
  have h₁ : (∫ ξ, g (x+ξ) ∂normal κ) = ∫ y, g y * bell (y-x) := by
    rw [normal_density,integral_withDensity_eq_integral_toReal_smul bell_measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_add_left_eq_self (fun y => g y * bell (y-x)) x]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (bell_nonneg ξ),add_sub_cancel_left,smul_eq_mul,mul_comm]
  rw [h₁,← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [Complex.ofReal_mul,bell_wave,Complex.ofReal_mul,mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice
end
