module

public import UniqueCFT.Entropy.Loop.Corner.PivotChange
public import UniqueCFT.Entropy.Loop.Corner.PivotIntegral
public import UniqueCFT.Entropy.Loop.Corner.PivotVanish
import Mathlib.Tactic.Linarith

/-! The pressure gap has a fixed value on each graph, independently
of the distance between the two pivots. After integration over lattice
placements the sweep is exactly a panel of aperture six. Its logarithmic
cost, divided by the pivot distance, tends to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Shoulder.Corner
open UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot

variable {S : Finset Sweep.Site → ℝ} {M s C : ℝ}

theorem pivot_gap (h : StripEntropy S M) (he : ExteriorDecay S)
    (hp : Panel.Budget S 6 C) (hs : 0 ≤ s) (A : ℝ) :
    (∫ x in Ioo (-A) A, ∫ β in Ioo 0 (π/2), gap S s x β) = 0 := by
  refine le_antisymm (ge_of_tendsto (tendsto_bound C) ?_)
    (integral_nonneg fun x => integral_nonneg fun β => gap_nonneg h he s x β)
  filter_upwards [eventually_gt_atTop (4*s), eventually_ge_atTop (2*A)] with T ht ha
  have hT : 0 < T := by linarith only [hs, ht]
  have hf := endpoints_fit hs ht
  have hl := measurable_pivotHeight s T 0
  have hr := measurable_pivotHeight s T (π/2)
  have hi := integral_cost h he hs ht
  rw [integral_sample hf hl hr] at hi
  have hj := Pivot.change hs ht ha (measurable_cost S hs ht) (cost_nonneg h he s T)
    (fun z => (le_abs_self _).trans (cost_bound h.site s T z)) (integrable_cost h hs ht)
  refine le_trans (le_of_eq ?_) (hj.trans (mul_le_mul_of_nonneg_left
    (hi.trans (hp T hT _ _ _ (hf.frame hl hr))) (div_nonneg (by norm_num) hT.le)))
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx =>
    setIntegral_congr_fun measurableSet_Ioo fun β hβ => ?_
  rw [cost_eq S hs ht ((abs_lt.mpr hx).trans_le (by linarith only [ha, hT]))
    (Ioo_subset_Ico_self hβ), defect_graph]

theorem pivot (h : StripEntropy S M) (he : ExteriorDecay S)
    (hp : Panel.Budget S 6 C) (hs : 0 ≤ s) :
    ∀ᵐ β ∂volume.restrict (Ioo 0 (π/2)), ∀ᵐ x : ℝ,
      TwoSided.inside S (graph s β) (Complex.mk (-profile s β x) (-x)) =
        TwoSided.pressure S (graph s β) (Complex.mk (-profile s β x) (-x)) :=
  ae_gap_of_integral h he (pivot_gap h he hp hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation
