module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianDomination
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Pressure
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Even

/-! Even moments of a nonnegative window in arbitrary normalizations of the
field, as needed for the one-step flat limits of large-charge/exponent.md. The
exponential moment is controlled by the variance of the same window, so every
even moment is bounded by a power of the variance with no loss of scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open Filter MeasureTheory QFTInfra.Foundation
open Critical (RealTest componentTest weightedSpin spinForm IsSpinSymmetric HasComponentPressure)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ : FieldLaw N}

/-- For nonnegative weights the pressure bound contains exactly the variance. -/
theorem integral_exp_weightedSpin_le (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (he : HasComponentPressure ν) (S : Finset Site) (c : Site → ℝ) (hc : ∀ x, 0 ≤ c x)
    (i : Fin N) (τ : ℝ) :
    (∫ σ, Real.exp (τ * weightedSpin S c σ i) ∂ν.toMeasure) ≤
      Real.exp (τ ^ 2 * (∫ σ, (weightedSpin S c σ i) ^ 2 ∂ν.toMeasure) / 2) := by
  have h := he i S (fun x => τ * c x)
  have hform : spinForm ν S (fun x => |τ * c x|) = τ ^ 2 * spinForm ν S c := by
    simp only [spinForm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hc x),abs_of_nonneg (hc y),← sq_abs τ]
    ring
  simp only [Critical.weightedSpin_apply,Finset.mul_sum,← mul_assoc]
  refine h.trans_eq (congrArg Real.exp ?_)
  simp only [← Critical.weightedSpin_apply]
  rw [hform,hs.integral_weightedSpin_sq ht]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  field_simp

theorem even_moment_le_at_scale (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν)
    (he : HasComponentPressure ν) (r : Scale) (t : ℝ) (i : Fin N) (χ : RealTest)
    (hχ : HasCompactSupport (⇑χ)) (hχ0 : ∀ y, 0 ≤ χ y) (m : ℕ) :
    (∫ σ, (t * fluctuation 0 r σ (componentTest i χ)) ^ (2*m) ∂ν.toMeasure) ≤
      2 * (4 * Real.exp 1 * m) ^ m *
        (∫ σ, (t * fluctuation 0 r σ (componentTest i χ)) ^ 2 ∂ν.toMeasure) ^ m := by
  obtain ⟨S,hS⟩ := exists_sample_finset r (fun _ : Fin 1 => χ) fun _ => hχ
  have hc (x : Site) : 0 ≤ windowWeight r χ x :=
    mul_nonneg (Real.rpow_nonneg r.property.le _) (hχ0 _)
  simp only [fluctuation_component r i χ (hS 0)]
  let X (σ : SpinConfiguration N) : ℝ := weightedSpin S (windowWeight r χ) σ i
  have hX : Continuous X := Critical.continuous_weightedSpin_apply N S _ i
  let V := ∫ σ, (t * X σ) ^ 2 ∂ν.toMeasure
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hq : V = t ^ 2 * ∫ σ, (X σ) ^ 2 ∂ν.toMeasure := by
    simp only [V,mul_pow]
    exact integral_const_mul _ _
  have h := Critical.even_integral_le_of_exp ν (X := fun σ => t * X σ)
    (continuous_const.mul hX) (Real.sqrt_nonneg V) (Real.sq_sqrt hV).ge (fun τ => ?_) m
  · rwa [pow_mul (Real.sqrt V),Real.sq_sqrt hV] at h
  · simp only [← mul_assoc]
    refine (integral_exp_weightedSpin_le hs ht he S _ hc i (τ * t)).trans
      (Real.exp_le_exp.mpr ?_)
    rw [mul_pow τ (Real.sqrt V),Real.sq_sqrt hV,hq,mul_pow,mul_assoc]
    exact half_le_self (mul_nonneg (sq_nonneg _) (hq ▸ hV))

theorem even_moment_le {ι : Type} {L : Filter ι} [L.NeBot] {R : ι → Scale} {s : ι → ℝ}
    (hs : IsSpinSymmetric ν) (ht : IsTranslationInvariant ν) (he : HasComponentPressure ν)
    (hl : HasFieldLimit L (fun k => ν.map (fun σ => s k • fluctuation 0 (R k) σ)) μ)
    (i : Fin N) (χ : RealTest) (hχ : HasCompactSupport (⇑χ)) (hχ0 : ∀ y, 0 ≤ χ y) (m : ℕ) :
    (∫ ω, (ω (componentTest i χ)) ^ (2*m) ∂μ.toMeasure) ≤
      2 * (4 * Real.exp 1 * m) ^ m * (∫ ω, (ω (componentTest i χ)) ^ 2 ∂μ.toMeasure) ^ m := by
  have h (k : ℕ) := (hl.2 k (fun _ => componentTest i χ)).2.2
  simp only [mixedMoment,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  refine le_of_tendsto_of_tendsto' (h (2*m)) (((h 2).pow m).const_mul _) fun k => ?_
  have hc (j : ℕ) : (∫ ω, (ω (componentTest i χ)) ^ j
      ∂(ν.map (fun σ => s k • fluctuation 0 (R k) σ)).toMeasure) =
      ∫ σ, (s k * fluctuation 0 (R k) σ (componentTest i χ)) ^ j ∂ν.toMeasure := by
    have hω : Continuous fun ω : Field N => (ω (componentTest i χ)) ^ j :=
      (continuous_eval_const (componentTest i χ)).pow j
    rw [ProbabilityMeasure.toMeasure_map,integral_map
      (continuous_smul_fluctuation (s k) 0 (R k)).measurable.aemeasurable hω.aestronglyMeasurable]
    rfl
  rw [hc,hc]
  exact even_moment_le_at_scale hs ht he (R k) (s k) i χ hχ hχ0 m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
