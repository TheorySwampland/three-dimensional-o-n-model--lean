module

public import ONModel3D.StatisticalMechanics.Axis

/-! Uniform approximation after a local Gibbs update transports equality of
expectations. This does not assert that the required approximants exist. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {F G : SpinConfiguration N → ℝ} {E : Set ℝ} {U : Set Site} {e : Spin N}

/-- An error estimate on conditional averages suffices, with no approximation
of the individual configurations. -/
theorem norm_sub_le_of_update_error (hμ : IsGibbsState β μ) (D : Finset Site)
    (hf : Integrable F μ.toMeasure) (hg : Integrable G μ.toMeasure)
    {ε : ℝ} (hu : ∀ σ : SpinConfiguration N,
      ‖(∫ τ, F τ ∂(updateLaw β D σ).toMeasure) -
        (∫ τ, G τ ∂(updateLaw β D σ).toMeasure)‖ ≤ ε) :
    ‖(∫ σ, F σ ∂μ.toMeasure) - (∫ σ, G σ ∂μ.toMeasure)‖ ≤ ε := by
  rw [integral_update_of_gibbs hμ D hf, integral_update_of_gibbs hμ D hg,
    ← integral_sub (integrable_update_of_gibbs hμ D hf) (integrable_update_of_gibbs hμ D hg)]
  simpa using norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
    (f := fun σ => (∫ τ, F τ ∂(updateLaw β D σ).toMeasure) -
      (∫ τ, G τ ∂(updateLaw β D σ).toMeasure)) (Eventually.of_forall hu)

theorem integral_eq_of_update_approx (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (hf : Integrable F μ.toMeasure) (hf' : Integrable F ν.toMeasure)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ (D : Finset Site) (G : SpinConfiguration N → ℝ),
      Integrable G μ.toMeasure ∧ Integrable G ν.toMeasure ∧
      (∫ σ, G σ ∂μ.toMeasure) = (∫ σ, G σ ∂ν.toMeasure) ∧
      ∀ σ : SpinConfiguration N, ‖(∫ τ, F τ ∂(updateLaw β D σ).toMeasure) -
        (∫ τ, G τ ∂(updateLaw β D σ).toMeasure)‖ ≤ ε) :
    (∫ σ, F σ ∂μ.toMeasure) = (∫ σ, F σ ∂ν.toMeasure) := by
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨D,G,hg,hg',he,hu⟩ := ha (ε/2) (half_pos hε)
  apply (dist_triangle_right _ _ (∫ σ, G σ ∂μ.toMeasure)).trans
  simp only [dist_eq_norm, zero_add]
  rw [← add_halves ε]
  refine add_le_add (norm_sub_le_of_update_error hμ D hf hg hu) ?_
  rw [he]
  exact norm_sub_le_of_update_error hν D hf' hg' hu

/-- A polynomial on squared components, masked by the same band at every
site of the patch, written as a finite sum of monomials. -/
def axisPolynomial (e : Spin N) (E : Set ℝ) (D : Finset Site)
    (s : Finset (↥D → ℕ)) (c : (↥D → ℕ) → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∑ n ∈ s, c n * axisMoment e E D n (fun i => σ i.val)

variable {D : Finset Site}

theorem integrable_axisPolynomial (e : Spin N) (hE : MeasurableSet E)
    (s : Finset (↥D → ℕ)) (c : (↥D → ℕ) → ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    Integrable (axisPolynomial e E D s c) μ.toMeasure :=
  integrable_finsetSum _ fun n _ =>
    (integrable_windowTest (measurable_axisMoment e hE n) (norm_axisMoment_le_one e E n) μ).const_mul _

theorem integral_axisPolynomial (e : Spin N) (hE : MeasurableSet E)
    (s : Finset (↥D → ℕ)) (c : (↥D → ℕ) → ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    (∫ σ, axisPolynomial e E D s c σ ∂μ.toMeasure) =
      ∑ n ∈ s, c n * windowMean (axisMoment e E D n) μ := by
  unfold axisPolynomial
  rw [integral_finsetSum s (fun n _ =>
    (integrable_windowTest (measurable_axisMoment e hE n)
      (norm_axisMoment_le_one e E n) μ).const_mul (c n))]
  simp only [integral_const_mul, windowMean]

/-- The finite-window approximation required from the reconstruction argument.
The patch is fixed before the accuracy, and the error is uniform in the exterior. -/
def HasAxisApproximation (β : ℝ) (e : Spin N) (E : Set ℝ) (U : Set Site)
    (F : SpinConfiguration N → ℝ) : Prop :=
  ∃ D : Finset Site, (D : Set Site) ⊆ U ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (s : Finset (↥D → ℕ)) (c : (↥D → ℕ) → ℝ), ∀ σ : SpinConfiguration N,
      ‖(∫ τ, F τ ∂(updateLaw β D σ).toMeasure) -
        (∫ τ, axisPolynomial e E D s c τ ∂(updateLaw β D σ).toMeasure)‖ ≤ ε

theorem AxisMomentsAgree.integral_eq (hm : AxisMomentsAgree e E U μ ν)
    (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν) (hE : MeasurableSet E)
    (hf : Integrable F μ.toMeasure) (hf' : Integrable F ν.toMeasure)
    (ha : HasAxisApproximation β e E U F) :
    (∫ σ, F σ ∂μ.toMeasure) = (∫ σ, F σ ∂ν.toMeasure) := by
  obtain ⟨D,hD,ha⟩ := ha
  apply integral_eq_of_update_approx hμ hν hf hf'
  intro ε hε
  obtain ⟨s,c,hu⟩ := ha ε hε
  refine ⟨D,axisPolynomial e E D s c,integrable_axisPolynomial e hE s c μ,
    integrable_axisPolynomial e hE s c ν,?_,hu⟩
  rw [integral_axisPolynomial e hE, integral_axisPolynomial e hE]
  exact Finset.sum_congr rfl fun n _ => congrArg (c n * ·) (hm D hD n)

end QFTModel.ONModel3D.StatisticalMechanics
end
