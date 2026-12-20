module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Circle.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Circle.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Circle.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Law

/-! Transport translation covariance and surface comparison from a fixed
projection to the aligned update averaged against its original law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Activation (Record)

variable {N : ℕ+} {i j : Fin N} {D Λ J : Finset Site} {F : SpinConfiguration N → ℝ}
open Activation (pr continuous_pr)

variable {μ : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ} {Ψ : SpinConfiguration N → ℝ}

theorem continuous_aligned_regenerate (h : i ≠ j) (β : ℝ) (D : Finset Site)
    (hf : Continuous F) :
    Continuous fun τ => regenerate h β D (pr i j τ) (alignedExterior h (pr i j τ)) F := by
  have hc := (continuous_regenerate h β D hf).comp
    (continuous_id.prodMk (continuous_alignedExterior h))
  have hd := hc.comp (continuous_pr i j)
  simp only [Function.comp_def,id_eq] at hd
  exact hd

theorem alignedUpdate_covariant (h : i ≠ j) (β : ℝ)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (a : Site) (D : Finset Site) :
    translate a (alignedUpdate h β (move a D) μ) = alignedUpdate h β D (translate a μ) := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_translate a _ f.continuous,
    integral_alignedUpdate h β (move a D) μ (F := fun τ => f (shift a τ))
      (f.continuous.comp (continuous_shift a)),
    integral_alignedUpdate h β D _ f.continuous,
    integral_translate a μ (continuous_aligned_regenerate h β D f.continuous)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun τ =>
    regenerate_shift h β a D (pr i j τ) (alignedExterior h (pr i j τ)) f.continuous)

theorem translate_alignedUpdate (h : i ≠ j) (β : ℝ) (ht : IsTranslationInvariant μ)
    (a : Site) (D : Finset Site) :
    translate a (alignedUpdate h β (move a D) μ) = alignedUpdate h β D μ := by
  rw [alignedUpdate_covariant,(translationInvariant_iff μ).mp ht a]

theorem regenerate_surface_subset (h : i ≠ j) (β : ℝ) (r : ℕ)
    (hs : box (r+1) ⊆ Λ) (U : Record i j) (τ ξ : SpinConfiguration N)
    (hc : Continuous Ψ) (hn : ∀ x, 0 ≤ Ψ x) (hd : DependsOn Ψ (box (r+1) : Set Site)) :
    regenerate h β Λ U τ Ψ ≤ Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) *
      regenerate h β (box (r+1)) U ξ Ψ := by
  let C := Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) *
    regenerate h β (box (r+1)) U ξ Ψ
  rw [← regenerate_nested h β hs U τ hc]
  refine le_trans (regenerate_mono h β Λ U τ (continuous_regenerate_at h β _ U hc)
    (continuous_const (y := C)) ?_) (regenerate_const h β Λ U τ C).le
  exact fun _ => regenerate_surface h β r U _ ξ hc hn hd

theorem alignedUpdate_surface (h : i ≠ j) (hg : IsGibbsState β μ) (r : ℕ)
    (hs : box (r+1) ⊆ Λ) (hc : Continuous Ψ) (hn : ∀ τ, 0 ≤ Ψ τ)
    (hd : DependsOn Ψ (box (r+1) : Set Site)) :
    (∫ τ, Ψ τ ∂(alignedUpdate h β Λ μ).toMeasure) ≤
      Real.exp (248 * |β| * ((box (r+1) \ box r).card : ℝ)) * ∫ τ, Ψ τ ∂μ.toMeasure := by
  rw [integral_alignedUpdate h β Λ μ hc,← integral_regenerate h hg (box (r+1)) hc,
    ← integral_const_mul]
  exact integral_mono
    ((continuous_aligned_regenerate h β Λ hc).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((continuous_regenerate_pr h β (box (r+1)) hc).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _)
    (fun τ => regenerate_surface_subset h β r hs (pr i j τ)
      (alignedExterior h (pr i j τ)) τ hc hn hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
