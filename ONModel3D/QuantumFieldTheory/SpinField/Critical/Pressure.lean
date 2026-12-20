module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Covariance

/-! Passage from a finite-source pressure estimate to the Laplace
transform of the complete smeared field at an arbitrary mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {hg : ∀ x, 0 ≤ spinTwoPoint ν x}

/-- The finite-source estimate needed for higher moments. Only one
component at a time is required, with arbitrary signed coefficients. -/
def HasComponentPressure (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (i : Fin N) (S : Finset Site) (c : Site → ℝ),
    (∫ σ, Real.exp (∑ x ∈ S, c x * (σ x).val i) ∂ν.toMeasure) ≤
      Real.exp (spinForm ν S (fun x => |c x|) / (2 * (N : ℝ)))

/-- Specialize the vector pressure inequality to a single direction.
The 1/N factor comes from the use of the dot correlation. -/
theorem componentPressure_of_vector
    (h : ∀ (S : Finset Site) (v : Site → SpinSpace N),
      (∫ σ, Real.exp (∑ x ∈ S, ⟪v x, (σ x).val⟫_ℝ) ∂ν.toMeasure) ≤
        Real.exp (spinForm ν S (fun x => ‖v x‖) / (2 * (N : ℝ)))) :
    HasComponentPressure ν := by
  intro i S c
  simpa only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial,
    PiLp.norm_single, Real.norm_eq_abs] using h S (fun x => EuclideanSpace.single i (c x))

theorem HasComponentPressure.integral_exp_cutoff_le (hp : HasComponentPressure ν)
    (ht : IsTranslationInvariant ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (a : Spacing) (i : Fin N) (f : RealTest) (t : ℝ) (S : Finset Site) :
    (∫ σ, Real.exp (t * cutoff ν a i f S σ) ∂ν.toMeasure) ≤
      Real.exp ((t * (envelopeConstant * testSize f))^2 / (2 * (N : ℝ))) := by
  have hb := hp i S (fun x => t * sampleCoeff ν a f x)
  simp only [cutoff_eq_sum, Finset.mul_sum, ← mul_assoc]
  refine hb.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity)))
  simpa only [sampleCoeff, envelopeConstant, mul_pow, sq_abs, mul_assoc] using
    spinForm_sample_le ht hg a S f t

theorem HasComponentPressure.integral_exp_le (hp : HasComponentPressure ν)
    (ht : IsTranslationInvariant ν) (hF : IsLatticeField (varianceUnit ν hg) F)
    (a : Spacing) (i : Fin N) (f : RealTest) (t : ℝ) :
    (∫ σ, Real.exp (t * F a σ (componentTest i f)) ∂ν.toMeasure) ≤
      Real.exp ((t * (envelopeConstant * testSize f))^2 / (2 * (N : ℝ))) :=
  le_of_tendsto' (tendsto_integral_cutoff hF a i f
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    (hp.integral_exp_cutoff_le ht hg a i f t)

/-- A dimension-free estimate for use in the moment bound. -/
theorem HasComponentPressure.integral_exp_le_sq (hp : HasComponentPressure ν)
    (ht : IsTranslationInvariant ν) (hF : IsLatticeField (varianceUnit ν hg) F)
    (a : Spacing) (i : Fin N) (f : RealTest) (t : ℝ) :
    (∫ σ, Real.exp (t * F a σ (componentTest i f)) ∂ν.toMeasure) ≤
      Real.exp ((t * (envelopeConstant * testSize f))^2) := by
  refine (hp.integral_exp_le ht hF a i f t).trans (Real.exp_le_exp.mpr ?_)
  have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast N.pos
  exact div_le_self (sq_nonneg _) (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
