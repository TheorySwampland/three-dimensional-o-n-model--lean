module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Outer
import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence

/-! The update at the parent wall reads only its first exterior layer.
This remains true of the full error budget with the prescribed
first-harmonic signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics PhaseDiagram

variable {β E : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D T J : Finset Site}
    {σ τ : SpinConfiguration 2}

private theorem boundary_fill (h : ∀ i ∈ neighborhood T \ T, σ i = τ i)
    (η : Pattern 2 T) (i : Site) (hi : i ∈ neighborhood T) :
    fillRegion T σ η i = fillRegion T τ η i := by
  by_cases hm : i ∈ T
  · simp [fillRegion, hm]
  simp [fillRegion, hm, h i (Finset.mem_sdiff.mpr ⟨hi, hm⟩)]

private theorem boundary_weight (h : ∀ i ∈ neighborhood T \ T, σ i = τ i)
    (β : ℝ) (η : Pattern 2 T) :
    weight β T (fun x => (σ x).val) η = weight β T (fun x => (τ x).val) η := by
  rw [weight_fill, weight_fill]
  congr 2
  apply Finset.sum_congr rfl
  intro e hm
  obtain ⟨ha, hb⟩ := endpoints_mem hm
  unfold target at hb
  rw [boundary_fill h _ _ ha, boundary_fill h _ _ hb]

theorem update_on_boundary (β : ℝ) (h : ∀ i ∈ neighborhood T \ T, σ i = τ i)
    {f : SpinConfiguration 2 → ℝ} (hf : Continuous f)
    (hl : ∀ ρ ξ, (∀ i ∈ neighborhood T, ρ i = ξ i) → f ρ = f ξ) :
    (∫ ρ, f ρ ∂(updateLaw β T σ).toMeasure) = ∫ ρ, f ρ ∂(updateLaw β T τ).toMeasure := by
  let F : C(SpinConfiguration 2, ℝ) := ⟨f, hf⟩
  have he (η : Pattern 2 T) : F (fillRegion T σ η) = F (fillRegion T τ η) :=
    hl _ _ (boundary_fill h η)
  exact (integral_updateLaw β T σ F).trans ((show resample β T F σ = resample β T F τ by
    simp only [resample, finiteExpectation, boundary_weight h, he]).trans
      (integral_updateLaw β T τ F).symm)

theorem channel_on_boundary (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (hc : C ⊆ D) (h : ∀ i ∈ neighborhood D \ D, σ i = τ i) (y : Pattern 2 C) :
    channel β μ D C σ y = channel β μ D C τ y := by
  have hs : neighborhood C ⊆ neighborhood D :=
    Finset.union_subset_union hc (Finset.union_subset_union
      (Finset.image_mono _ (incident_mono hc)) (Finset.image_mono _ (incident_mono hc)))
  have ht : Continuous fun ρ => conditionalDensity β C ρ y :=
    (continuous_conditionalDensity 2 C).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  simp only [channel, LayerBridge.Exterior.ratio, windowDensity_apply]
  apply congrArg (· / _)
  apply update_on_boundary β h ht
  intro ρ ξ he
  have he' : ∀ i ∈ neighborhood C, ρ i = ξ i := fun i hi => he _ (hs hi)
  simp only [conditionalDensity, weight_eq_of_neighborhood he']

theorem error_on_boundary (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (hc : C ⊆ D) (h : ∀ i ∈ neighborhood D \ D, σ i = τ i) :
    error β μ D C (signal β μ D C) σ = error β μ D C (signal β μ D C) τ := by
  have he := funext (channel_on_boundary β μ hc h)
  have hg : signal β μ D C σ = signal β μ D C τ := by
    funext i
    simp only [signal, he]
  rw [error, error, he, hg]

theorem budget_on_boundary (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (hc : C ⊆ D) (hd : neighborhood D ⊆ T)
    (h : ∀ i ∈ neighborhood T \ T, σ i = τ i) :
    budget β μ T D C (signal β μ D C) σ = budget β μ T D C (signal β μ D C) τ :=
  update_on_boundary β h (continuous_error β μ D C (continuous_signal β μ D C))
    (fun _ _ he => error_on_boundary β μ hc (fun i hi =>
      he i (subset_neighborhood T (hd (Finset.mem_sdiff.mp hi).1))))

theorem budget_measurable (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (T D C : Finset Site) (E : ℝ) :
    MeasurableSet {σ | E < budget β μ T D C (signal β μ D C) σ} :=
  (isOpen_lt continuous_const (continuous_budget β μ T D C (continuous_signal β μ D C))).measurableSet

theorem budget_event_on (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (hc : C ⊆ D) (hd : neighborhood D ⊆ T) (ht : neighborhood T \ T ⊆ J)
    (E : ℝ) (σ τ : SpinConfiguration 2) (h : ∀ i ∈ J, σ i = τ i) :
    σ ∈ {ξ | E < budget β μ T D C (signal β μ D C) ξ} ↔
      τ ∈ {ξ | E < budget β μ T D C (signal β μ D C) ξ} := by
  simp only [Set.mem_ofPred_eq, budget_on_boundary β μ hc hd (fun i hi => h i (ht hi))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
