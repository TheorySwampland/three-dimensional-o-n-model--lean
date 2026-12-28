module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Content

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Bounded angular tests have genuine magnetic weak projections
along an ultrafilter. Their values against every lift of a magnetic
event determine a Radon–Nikodym derivative. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {w : I → Annulus t} {E F : Set (I → ℝ)}
  {A B : ι → Set Spin} {X : ι → Reading} {U : Ultrafilter ι}
  {y z : (I → ℝ) → ℝ}

def WeakImage (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (w : I → Annulus t)
    (X : ι → Reading) (y : (I → ℝ) → ℝ) : Prop :=
  Measurable y ∧ (∀ x, y x ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ E A, Lift h l j w E A →
      Tendsto (fun i => ∫ σ in A i, X i σ ∂vacuum) l (𝓝 (∫ x in E, y x ∂record w Q))

theorem WeakImage.int (hy : WeakImage h l j w X y) : Integrable y (record w Q) :=
  .of_bound hy.1.aestronglyMeasurable 1 (.of_forall fun x =>
    (Real.norm_of_nonneg (hy.2.1 x).1).trans_le (hy.2.1 x).2)

theorem WeakImage.change (hy : WeakImage h l j w X y) (hz : Measurable z)
    (hb : ∀ x, z x ∈ Set.Icc (0:ℝ) 1) (he : z =ᵐ[record w Q] y) :
    WeakImage h l j w X z := by
  refine ⟨hz,hb,fun E A ha => ?_⟩
  rw [integral_congr_ae (ae_restrict_of_ae he)]
  exact hy.2.2 E A ha

theorem weak_image (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j (U : Filter ι) atTop)
    (w : I → Annulus t) (hx : ∀ i, Valid (X i)) :
    ∃ y, WeakImage h (U : Filter ι) j w X y := by
  obtain ⟨v,hv⟩ := values_exist h hν hS hj w hx
  obtain ⟨ρ,hρ,hm⟩ := content_measure (fun E => (hv E).1)
    (fun _ _ he hf hd => hv.add hν hS hj hx he hf hd)
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ hρ
  let y := fun x => min 1 (ρ.rnDeriv (record w Q) x).toReal
  refine ⟨y,measurable_const.min (ρ.measurable_rnDeriv _).ennreal_toReal,
    fun _ => ⟨le_min zero_le_one ENNReal.toReal_nonneg,min_le_left ..⟩,fun E A ha => ?_⟩
  have he : y =ᵐ[record w Q] (fun x => (ρ.rnDeriv (record w Q) x).toReal) := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hρ] with x h₁
    exact min_eq_right (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h₁)
  rw [integral_congr_ae (ae_restrict_of_ae he),
    Measure.setIntegral_toReal_rnDeriv hρ.absolutelyContinuous,hm _ ha.measurable]
  exact (hv E).2 A ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
