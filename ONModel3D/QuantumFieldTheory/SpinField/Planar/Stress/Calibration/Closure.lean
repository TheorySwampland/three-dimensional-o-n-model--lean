module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Start

/-!
# Starting a common calibration on the prescribed magnetic field

The continuum inputs to the antipodal test are only the spin-four restriction,
the mixed three-point formula and point splitting. Neither the contact limit
nor any already calibrated lattice realization is used.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B ε C : ℝ}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}
    {G : ScalarStressKernel 2 (Fin 2)} {Q : Gap.Tests}

/-- The opening estimates for both cubic components, following the single-wall
start and the fixed-ratio antipodal measurement. -/
theorem templateStart_of_splitting (hν : IsFreeBoundaryState betaChi ν)
    (hS : Scaling.IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    (hs : HasPointSplitting G Δ B) (ht : HasStressThreePoint G Δ)
    (hc : PredictionComparison IsBoundedObservable) (hi : ∀ c, Shell.Initial Δ B z c)
    (hε : 0 ≤ ε) (hf : ∀ c, FiniteComparison ν Δ c ε C) :
    ∃ F, ∀ c, TemplateStart ν Δ B z c ε F :=
  common_template_start fun c => templateStart_of_initial hε (hf c) hc (hi c)
    (template_antipodal_start_of_splitting hν hS h hm hs ht c)

/-- The full fixed-template calibration, including a moving comparison for
every calibration on this magnetic field. The two widths are chosen independently. -/
theorem calibration_of_cubic_closure (hν : IsFreeBoundaryState betaChi ν)
    (hS : Scaling.IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    (hs : HasPointSplitting G Δ B) (ht : HasStressThreePoint G Δ)
    (hc : PredictionComparison IsBoundedObservable) (hi : ∀ c, Shell.Initial Δ B z c)
    (hcl : ∀ c, Gap.ClosedAt ν Q c 3)
    (hid : ∀ c, ∃ p A, 3 < p ∧ Gap.Identified ν Q Δ c p A) :
    ∃ ε C F : ℝ, 0 < ε ∧ (∀ c, FiniteComparison ν Δ c ε C) ∧
      (∀ c, MeterBound ν Δ c ε) ∧ (∀ c, TemplateStart ν Δ B z c ε F) ∧
      (∃ R₀ : ℕ+, ∀ base : Part → ℕ+, (∀ c, R₀ ≤ base c) →
        ∃ D, D.base = base ∧ Calibrated ν Δ B z D) ∧
      ∀ D, Calibrated ν Δ B z D → ∀ c, MovingComparison ν Δ B z D c ε (ε / 2) := by
  obtain ⟨ε, hε, hu⟩ := comparison_of_cubic_closure hc hcl hid
  obtain ⟨⟨C, hf⟩, hmeter⟩ := hu ε hε.le le_rfl
  obtain ⟨F, hstart⟩ := templateStart_of_splitting hν hS h hm hs ht hc hi hε.le hf
  obtain ⟨R₀, hR₀⟩ := eventually_calibrated_of_comparison hε hf hstart
  refine ⟨ε, C, F, hε, hf, hmeter, hstart, ⟨R₀, fun base hb => ?_⟩,
    fun _ hD c => hD.moving_comparison hε (hf c) (hmeter c)⟩
  obtain ⟨_, hD⟩ := hR₀ base hb
  exact ⟨_, rfl, hD⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
