module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Template

/-!
# Calibration from the finite comparison and the initial template estimates

Both cubic components share the exponent and the cutoff. The two fixed widths
can be chosen independently above one threshold.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Calibration

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
    {z : Spacing → Spacing} {ε C M : ℝ}

/-- The same initial estimates work for every sufficiently large pair of
fixed widths. The measured factors are extended positively at early radii. -/
theorem eventually_calibrated_of_comparison (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C)
    (hs : ∀ c, TemplateStart ν Δ B z c ε M) :
    ∃ R₀ : ℕ+, ∀ base : Part → ℕ+, (∀ c, R₀ ≤ base c) →
      let w := fun c => antipodal ν Δ c (template Δ B z (base c) (polarization c))
      ∃ cutoff, Calibrated ν Δ B z
        ⟨base, fun c => positiveFactor (w c), fun c => leading ν Δ c (w c), cutoff⟩ := by
  obtain ⟨H, θ, e, hM, ht⟩ := Tolerance.exists_margin hε C M
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1
    ((Reference.templates ht hM (hf .diagonal) (hs .diagonal)).and
      (Reference.templates ht hM (hf .shear) (hs .shear)))
  refine ⟨R₀, fun base hb =>
    exists_calibrated_of_antipodal base (half_pos hε) (fun c => ?_)⟩
  have href : ∃ t, Reference ν Δ c ε H
      (template Δ B z (base c) (polarization c)) (base c).val t := by
    cases c with
    | diagonal => exact (hR₀ _ (hb .diagonal)).1
    | shear => exact (hR₀ _ (hb .shear)).2
  obtain ⟨_, h⟩ := href
  exact ⟨h.eventually_pos, h.slow ht.height (hf c),
    fun _ hX => ⟨_, h.powerSaving ht (hf c) hX⟩, h.template_limit ht (hf c) (hs c)⟩

/-- The finite-box estimates imply all clauses of the original calibration,
including the common power and the common width cutoff. -/
theorem exists_calibrated_of_comparison (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C)
    (hs : ∀ c, TemplateStart ν Δ B z c ε M) :
    ∃ D, Calibrated ν Δ B z D := by
  obtain ⟨R₀, hR₀⟩ := eventually_calibrated_of_comparison hε hf hs
  obtain ⟨_, h⟩ := hR₀ (fun _ => R₀) (fun _ => le_rfl)
  exact ⟨_, h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
