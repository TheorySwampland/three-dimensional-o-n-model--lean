module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RotationDerivative
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Ward
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Single-spin readings in the lattice Ward bound of continuity/ergodic.md,
lines 89–102, as used in longitudinal-zero/short.md, line 9. The local flow
differentiates the observable as well as the exchange weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory
open StatisticalMechanics.PhaseDiagram.Infrared

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
    {B : Generator N} {F G : Spin N → ℝ}

def centeredReading (μ : ProbabilityMeasure (SpinConfiguration N)) (F : Spin N → ℝ)
    (b : Site →₀ ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ b.support, b x * (F (σ x) - ∫ τ, F (τ 0) ∂μ.toMeasure)

theorem continuous_centeredReading (μ : ProbabilityMeasure (SpinConfiguration N))
    (hF : Continuous F) (b : Site →₀ ℝ) : Continuous (centeredReading μ F b) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul
    ((hF.comp (continuous_apply x)).sub continuous_const)

theorem hasDerivAt_centeredReading (μ : ProbabilityMeasure (SpinConfiguration N))
    (h : RotationDerivative B F G) (a b : Site →₀ ℝ) (t : ℝ) (σ : SpinConfiguration N) :
    HasDerivAt (fun r => centeredReading μ F b (flow B a r σ))
      (∑ x ∈ b.support, a x * b x * G (flow B a t σ x)) t := by
  unfold centeredReading
  refine HasDerivAt.fun_sum fun x _ => ?_
  have hx : HasDerivAt (fun r => F (flow B a r σ x)) (a x * G (flow B a t σ x)) t := by
    have hd := (h.deriv (σ x) (t * a x)).scomp t ((hasDerivAt_id' t).mul_const (a x))
    simp only [one_mul, smul_eq_mul] at hd
    exact hd
  refine ((hx.sub_const (∫ τ, F (τ 0) ∂μ.toMeasure)).const_mul (b x)).congr_deriv ?_
  ring

theorem reading_ward_identity (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (h : RotationDerivative B F G) (a b : Site →₀ ℝ) :
    (∑ x ∈ b.support, a x * b x) * (∫ σ, G (σ 0) ∂μ.toMeasure) =
      β * ∫ σ, centeredReading μ F b σ * score B a σ ∂μ.toMeasure := by
  have hmean (x : Site) : (∫ σ, G (σ x) ∂μ.toMeasure) = ∫ σ, G (σ 0) ∂μ.toMeasure := by
    have hc : Continuous (fun σ : SpinConfiguration N => G (σ 0)) :=
      h.continuous_deriv.comp (continuous_apply 0)
    have he := integral_map (ht x).aemeasurable hc.aestronglyMeasurable
    rw [(ht x).map_eq] at he
    simpa only [add_zero] using he.symm
  have hc (x : Site) : Continuous (fun σ : SpinConfiguration N => a x * b x * G (σ x)) :=
    continuous_const.mul (h.continuous_deriv.comp (continuous_apply x))
  have hv := gibbs_variation hg B a (continuous_centeredReading μ h.continuous b)
    (G := fun σ => ∑ x ∈ b.support, a x * b x * G (σ x))
    (continuous_finsetSum _ fun x _ => hc x) (hasDerivAt_centeredReading μ h a b)
  rw [← hv, integral_finsetSum _ (fun x _ =>
    (hc x).integrable_of_hasCompactSupport (.of_compactSpace _)), Finset.sum_mul]
  simp_rw [integral_const_mul, hmean]

theorem reading_ward_bound (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hβ : 0 ≤ β) (hc : ∀ x, ‖B.op x‖ ≤ ‖x‖) (h : RotationDerivative B F G)
    (a b : Site →₀ ℝ) :
    ((∑ x ∈ b.support, a x * b x) * (∫ σ, G (σ 0) ∂μ.toMeasure))^2 ≤
      β * stiffness a * ∫ σ, (centeredReading μ F b σ)^2 ∂μ.toMeasure := by
  have hr : (∫ σ, response B a σ ∂μ.toMeasure) ≤ stiffness a := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono ((continuous_response B a).integrable_of_hasCompactSupport
        (μ := μ.toMeasure) (.of_compactSpace _)) (integrable_const _) (response_le B hc a)
  rw [reading_ward_identity ht hg h a b, mul_pow]
  refine (mul_le_mul_of_nonneg_left (integral_product_sq_le μ
    (continuous_centeredReading μ h.continuous b) (continuous_score B a)) (sq_nonneg β)).trans ?_
  rw [← mul_assoc, sq β, mul_assoc β β, ← integral_response hg]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hβ)
    (integral_nonneg fun _ => sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
end
