module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Integral
import Mathlib.Tactic

/-! Pull the old density back through the first coordinate. The
enlarged actual law and its output are probability measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload

open MeasureTheory Finset
open Four.Stream
open Five.Change (Moment)
open scoped ENNReal

section Tilt

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {ρ : Y → ℝ} {B : ℝ}

theorem Tilt.pullback (ht : Tilt ν ρ B) {r : X → Y} (hr : MeasurePreserving r μ ν) :
    Tilt μ (fun x => ρ (r x)) B where
  measurable := ht.measurable.comp hr.measurable
  nonneg x := ht.nonneg _
  integrable := hr.integrable_comp_of_integrable ht.integrable
  mass := by
    refine Eq.trans ?_ ht.mass
    rw [← hr.map_eq, integral_map hr.aemeasurable ht.measurable.aestronglyMeasurable]
  sq_integrable := hr.integrable_comp_of_integrable ht.sq_integrable
  sq_le := by
    refine le_trans (le_of_eq ?_) ht.sq_le
    rw [← hr.map_eq, integral_map hr.aemeasurable
      (ht.measurable.pow_const 2).aestronglyMeasurable]

theorem Tilt.probability (ht : Tilt ν ρ B) :
    IsProbabilityMeasure (ν.withDensity (fun x => ENNReal.ofReal (ρ x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ht.integrable (ae_of_all _ ht.nonneg),
    ht.mass, ENNReal.ofReal_one]

end Tilt

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {G : Graph N V E} {m : ℕ} {Δ C R B : ℝ}
  {π : World N V E m → Finset E → ℝ} {ρ : World N V E m → ℝ}

theorem joint_probability (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) (ht : Tilt (G.law m Δ) ρ B) :
    IsProbabilityMeasure (joint G m Δ C R π ρ) :=
  (ht.pullback (first_preserving G hC hκ hp)).probability

theorem count_integrable (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) (ht : Tilt (G.law m Δ) ρ B) :
    Integrable count (joint G m Δ C R π ρ) := by
  have := joint_probability hC hκ hp ht
  refine Integrable.of_bound measurable_count.aestronglyMeasurable (Fintype.card E) ?_
  exact ae_of_all _ fun z => by
    rw [count, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (card_le_univ _)

variable [DecidableEq V] [DecidableEq E]

theorem law_probability (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) (ht : Tilt (G.law m Δ) ρ B) :
    IsProbabilityMeasure (law G m Δ C R π ρ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_out G m).aemeasurable).mpr
    (joint_probability hC hκ hp ht)

theorem out_preserving (G : Graph N V E) (m : ℕ) (Δ C R : ℝ)
    (π : World N V E m → Finset E → ℝ) (ρ : World N V E m → ℝ) :
    MeasurePreserving (out G) (joint G m Δ C R π ρ) (law G m Δ C R π ρ) :=
  ⟨measurable_out G m, rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload
end
