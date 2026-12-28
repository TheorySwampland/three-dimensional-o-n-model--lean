module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Finish
import Mathlib.MeasureTheory.Measure.Prod

/-! The height variable is sampled independently of the completed
trial table. Only magnetic records with all windows inside the fixed
region need a measurable height cost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid.MagneticPrice

open Finset StatisticalMechanics MeasureTheory Scale
open Trial.Magnetic (Tag)
open scoped ENNReal

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid ν R N} {U V : Finset Site}
    {F : Finset Tag → ℝ} {E A : ℝ} (p : t.MagneticPrice U V F E A)
    {c : Site}

include p

theorem completed_nonnegative (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N)
    (hp : ∀ L, Inside V L → 0 ≤ F L) :
    (∫⁻ ω, ∫⁻ z, ENNReal.ofReal (F (t.complete U ω z)) ∂t.exits U ∂(t.law U).toMeasure) ≤
      ENNReal.ofReal (F ∅ + (t.B U).card * E +
        512000 * A * ((1 + 18/epsilon t.α) * t.J * t.C * N^(-epsilon t.α/2))) := by
  have hl (ω : t.Ω U) (z : t.Stops U) : 0 ≤ F (t.complete U ω z) :=
    hp _ (p.record_inside ω z univ)
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (p.completed hu hn))
  rw [ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (ae_of_all _ fun ω => integral_nonneg (hl ω))]
  exact lintegral_congr (fun ω =>
    (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ (hl ω))).symm)

theorem completed_height (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (G : X → Finset Tag → ℝ≥0∞) (hm : ∀ L, Inside V L → Measurable fun x => G x L)
    (hp : ∀ L, Inside V L → 0 ≤ F L)
    (hg : ∀ L, Inside V L → (∫⁻ x, G x L ∂μ) ≤ ENNReal.ofReal (F L)) :
    (∫⁻ x, ∫⁻ ω, ∫⁻ z, G x (t.complete U ω z) ∂t.exits U ∂(t.law U).toMeasure ∂μ) ≤
      ENNReal.ofReal (F ∅ + (t.B U).card * E +
        512000 * A * ((1 + 18/epsilon t.α) * t.J * t.C * N^(-epsilon t.α/2))) := by
  have hm₁ (ω : t.Ω U) : Measurable (Function.uncurry
      fun x z => G x (t.complete U ω z)) :=
    measurable_from_prod_countable_left fun z => hm _ (p.record_inside ω z univ)
  have hm₂ : Measurable (Function.uncurry fun x ω =>
      ∫⁻ z, G x (t.complete U ω z) ∂t.exits U) :=
    measurable_from_prod_countable_left fun ω => (hm₁ ω).lintegral_prod_right
  refine le_trans ?_ (p.completed_nonnegative hu hn hp)
  rw [lintegral_lintegral_swap hm₂.aemeasurable]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [lintegral_lintegral_swap (hm₁ ω).aemeasurable]
  exact lintegral_mono fun z => hg _ (p.record_inside ω z univ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid.MagneticPrice
