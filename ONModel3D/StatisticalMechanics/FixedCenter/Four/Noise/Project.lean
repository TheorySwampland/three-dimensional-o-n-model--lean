module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Single
public import Mathlib.Probability.ProductMeasure

/-! Forgetting coordinates of the noisy record preserves the product
Gaussian laws with their original means. The formulas also apply to
integrable weights known only up to null sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise

open MeasureTheory ProbabilityTheory Finset
open Divergence (observable)

variable {T Ω : Type} [Fintype T] [DecidableEq T] [MeasurableSpace Ω]

variable {S R : Finset T}

theorem integral_preserving {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} {p : X → Z} (h : MeasurePreserving p μ ν)
    {f : Z → ℝ} (hf : AEStronglyMeasurable f ν) : (∫ x, f (p x) ∂μ) = ∫ z, f z ∂ν := by
  rw [← h.map_eq] at hf ⊢
  exact (integral_map h.measurable.aemeasurable hf).symm

omit [DecidableEq T] in
theorem preserving_read (S : Finset T) (Y : T → ℝ) :
    MeasurePreserving (read S) (gaussian Y 1) (channel S Y) := by
  refine ⟨measurable_restrict (X := fun _ => ℝ) S, ?_⟩
  have h := Measure.infinitePi_map_restrict (I := S) (fun i => gaussianReal (Y i) 1)
  rw [Measure.infinitePi_eq_pi] at h
  exact h

omit [Fintype T] [DecidableEq T] in
theorem preserving_project (h : S ⊆ R) (Y : T → ℝ) :
    MeasurePreserving (project h) (channel R Y) (channel S Y) :=
  ⟨measurable_restrict₂ (X := fun _ => ℝ) h,
    (isProjectiveMeasureFamily_pi (fun i => gaussianReal (Y i) 1) R S h).symm⟩

omit [DecidableEq T] in
theorem integral_full (S : Finset T) (Y : T → ℝ) (f : (S → ℝ) → ℝ) (hf : Measurable f) :
    (∫ x, full Y x * f (read S x)) = ∫ x, phi S Y x * f x := by
  rw [← (full_density Y).integral, ← (channel_density S Y).integral]
  exact integral_preserving (preserving_read S Y) hf.aestronglyMeasurable

omit [Fintype T] [DecidableEq T] in
theorem integral_project_ae (h : S ⊆ R) (Y : T → ℝ) {f : (S → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (channel S Y)) :
    (∫ x, phi R Y x * f (project h x)) = ∫ x, phi S Y x * f x := by
  rw [← (channel_density R Y).integral, ← (channel_density S Y).integral]
  exact integral_preserving (preserving_project h Y) hf

omit [Fintype T] [DecidableEq T] in
theorem integral_project (h : S ⊆ R) (Y : T → ℝ) (f : (S → ℝ) → ℝ) (hf : Measurable f) :
    (∫ x, phi R Y x * f (project h x)) = ∫ x, phi S Y x * f x :=
  integral_project_ae h Y hf.aestronglyMeasurable

omit [Fintype T] [DecidableEq T] in
theorem projected (h : S ⊆ R) (Y : T → ℝ) {f : (S → ℝ) → ℝ}
    (hf : Integrable (fun x => phi S Y x * f x)) :
    Integrable (fun x => phi R Y x * f (project h x)) ∧
      (∫ x, phi R Y x * f (project h x)) = ∫ x, phi S Y x * f x := by
  have hi := (integrable_channel_iff S Y f).mpr hf
  exact ⟨(channel_density R Y).integrable
    ((preserving_project h Y).integrable_comp_of_integrable hi), integral_project_ae h Y
      hi.aestronglyMeasurable⟩

omit [DecidableEq T] in
theorem full_projected (S : Finset T) (Y : T → ℝ) {f : (S → ℝ) → ℝ}
    (hf : Integrable (fun x => phi S Y x * f x)) :
    Integrable (fun x => full Y x * f (read S x)) ∧
      (∫ x, full Y x * f (read S x)) = ∫ x, phi S Y x * f x := by
  have hi := (integrable_channel_iff S Y f).mpr hf
  refine ⟨(full_density Y).integrable ((preserving_read S Y).integrable_comp_of_integrable hi), ?_⟩
  rw [← (full_density Y).integral, ← (channel_density S Y).integral]
  exact integral_preserving (preserving_read S Y) hi.aestronglyMeasurable

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise
end
