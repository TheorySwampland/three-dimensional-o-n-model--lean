module

public import ONModel3D.StatisticalMechanics.Boundary

/-! Bounded Borel probes formed from the square of a single spin component.
A fixed test set may be a slab, and the observed squared components can be
restricted to an arbitrary Borel band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {S : Finset Site} {β : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)} {E : Set ℝ} {U : Set Site} {e : Spin N}

/-- Slab of integer half-width `m+1` with normal coordinate `k`. -/
def slab (k : Fin 3) (a : ℤ) (m : ℕ) : Set Site :=
  {x | a - m - 1 ≤ x k ∧ x k ≤ a + m + 1}

def axisSquare (e s : Spin N) : ℝ := ⟪e.val,s.val⟫_ℝ ^ 2

theorem continuous_axisSquare (e : Spin N) : Continuous (axisSquare e) :=
  (continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal).pow 2

theorem norm_axisSquare_le_one (e s : Spin N) : ‖axisSquare e s‖ ≤ 1 := by
  have h : ‖⟪e.val,s.val⟫_ℝ‖ ≤ 1 := by
    simpa [norm_eq_of_mem_sphere] using norm_inner_le_norm (𝕜 := ℝ) e.val s.val
  rw [axisSquare, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h

/-- Each site must report a value in `E`, even at exponent zero.
Taking `E = Set.univ` observes the unrestricted joint moment. -/
def axisMoment (e : Spin N) (E : Set ℝ) (S : Finset Site) (n : ↥S → ℕ)
    (η : Pattern N S) : ℝ :=
  ∏ i, E.indicator (fun q => q ^ n i) (axisSquare e (η i))

theorem axisMoment_univ (e : Spin N) (n : ↥S → ℕ) (η : Pattern N S) :
    axisMoment e Set.univ S n η = ∏ i, (⟪e.val,(η i).val⟫_ℝ ^ 2) ^ n i := by
  simp only [axisMoment, Set.indicator_univ, axisSquare]

theorem measurable_axisMoment (e : Spin N) (hE : MeasurableSet E) (n : ↥S → ℕ) :
    Measurable (axisMoment e E S n) :=
  Finset.measurable_prod _ fun i _ =>
    (((measurable_id.pow_const (n i)).indicator hE).comp
      ((continuous_axisSquare e).comp (continuous_apply i)).measurable)

theorem continuous_axisMoment (e : Spin N) (n : ↥S → ℕ) :
    Continuous (axisMoment e Set.univ S n) := by
  unfold axisMoment
  simp only [Set.indicator_univ]
  exact continuous_finsetProd _ fun i _ =>
    ((continuous_axisSquare e).comp (continuous_apply i)).pow (n i)

theorem norm_axisMoment_le_one (e : Spin N) (E : Set ℝ) (n : ↥S → ℕ) (η : Pattern N S) :
    ‖axisMoment e E S n η‖ ≤ 1 := by
  rw [axisMoment, norm_prod]
  refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) ?_
  intro i _
  by_cases hi : axisSquare e (η i) ∈ E
  · rw [Set.indicator_of_mem hi, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_axisSquare_le_one _ _)
  · simp [Set.indicator_of_notMem hi]

/-- Equality of all the finite joint measurements on a fixed set of sites. -/
def AxisMomentsAgree (e : Spin N) (E : Set ℝ) (U : Set Site)
    (μ ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ S : Finset Site, (S : Set Site) ⊆ U → ∀ n : ↥S → ℕ,
    windowMean (axisMoment e E S n) μ = windowMean (axisMoment e E S n) ν

private def axisTests (e : Spin N) (E : Set ℝ) (U : Set Site) (S : Finset Site)
    (F : Pattern N S → ℝ) : Prop :=
  (S : Set Site) ⊆ U ∧ ∃ n, F = axisMoment e E S n

private theorem axisTests_valid (e : Spin N) (hE : MeasurableSet E) (U : Set Site) :
    ∀ S F, axisTests e E U S F → Measurable F ∧ ∃ C, ∀ η, ‖F η‖ ≤ C := by
  rintro S _ ⟨_,n,rfl⟩
  exact ⟨measurable_axisMoment e hE n, 1, norm_axisMoment_le_one e E n⟩

private theorem recognizes_axis
    (hid : ∀ μ, IsGibbsState β μ → AxisMomentsAgree e E U μ ν → μ = ν) :
    RecognizesGibbs β ν (axisTests e E U) :=
  fun μ hμ hm => hid μ hμ (fun S hS n => hm S _ ⟨hS,n,rfl⟩)

/-- If these observations identify the given Gibbs state, uniqueness for
arbitrary Gibbs laws is equivalent to the uniform deterministic-boundary test. -/
theorem gibbs_unique_iff_axis (hν : IsGibbsState β ν) (hE : MeasurableSet E)
    (hid : ∀ μ, IsGibbsState β μ → AxisMomentsAgree e E U μ ν → μ = ν) :
    {μ : ProbabilityMeasure (SpinConfiguration N) | IsGibbsState β μ}.Subsingleton ↔
      ∀ S : Finset Site, (S : Set Site) ⊆ U → ∀ n : ↥S → ℕ,
        VanishingBoundaryOscillation β (axisMoment e E S n) := by
  rw [gibbs_unique_iff_oscillation hν (axisTests_valid e hE U) (recognizes_axis hid)]
  constructor
  · exact fun h S hS n => h S _ ⟨hS,n,rfl⟩
  · rintro h S _ ⟨hS,n,rfl⟩
    exact h S hS n

/-- The fixed-origin free-box criterion only uses the original integer radii
and the original zero exterior vectors. -/
theorem free_iff_axis (hE : MeasurableSet E)
    (hid : ∀ μ, IsGibbsState β μ → AxisMomentsAgree e E U μ ν → μ = ν) :
    IsFreeBoundaryState β ν ↔ ∀ S : Finset Site, (S : Set Site) ⊆ U → ∀ n : ↥S → ℕ,
      Tendsto (fun r => freeWindowMean β r (axisMoment e E S n)) atTop
        (𝓝 (windowMean (axisMoment e E S n) ν)) := by
  rw [free_iff_windowMean (axisTests_valid e hE U) (recognizes_axis hid)]
  constructor
  · exact fun h S hS n => h S _ ⟨hS,n,rfl⟩
  · rintro h S _ ⟨hS,n,rfl⟩
    exact h S hS n

end QFTModel.ONModel3D.StatisticalMechanics
end
