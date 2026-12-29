module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.NormNum

/-! The squared prediction loss is a bounded test on the joint finite
record, and its weighted sum is the actual spin expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Outside

open MeasureTheory Scaling.Equator.Plane Scaling.Equator.Loop.Time.Light.Wave
open UniqueCFT.Entropy (readPattern)

variable {S T D : Finset Bit}

def digitLoss (hs : S ⊆ D) (ht : T ⊆ D)
    (f : UniqueCFT.Entropy.Pattern S → ℝ) (g : UniqueCFT.Entropy.Pattern T → ℝ)
    (p : UniqueCFT.Entropy.Pattern D) : ℝ :=
  (f (restrictBits hs p) - g (restrictBits ht p)) ^ 2

theorem digitLoss_le_four (hs : S ⊆ D) (ht : T ⊆ D)
    {f : UniqueCFT.Entropy.Pattern S → ℝ} {g : UniqueCFT.Entropy.Pattern T → ℝ}
    (hf : ∀ p, |f p| ≤ 1) (hg : ∀ p, |g p| ≤ 1) (p : UniqueCFT.Entropy.Pattern D) :
    |digitLoss hs ht f g p| ≤ 4 := by
  rw [digitLoss, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have h := (abs_sub _ _).trans (add_le_add (hf (restrictBits hs p)) (hg (restrictBits ht p)))
  convert pow_le_pow_left₀ (abs_nonneg _) h 2 using 1
  norm_num

theorem sum_digitLoss (ν : ProbabilityMeasure (SpinConfiguration 2)) (hs : S ⊆ D) (ht : T ⊆ D)
    (f : UniqueCFT.Entropy.Pattern S → ℝ) (g : UniqueCFT.Entropy.Pattern T → ℝ) :
    (∑ p : UniqueCFT.Entropy.Pattern D, UniqueCFT.Entropy.weight (data ν) p * digitLoss hs ht f g p) =
      ∫ σ, (f (readPattern S (word σ)) - g (readPattern T (word σ))) ^ 2 ∂ν.toMeasure := by
  let L := digitLoss hs ht f g
  have hr : Measurable (readPattern D) := Measurable.of_eval fun _ => measurable_pi_apply _
  have hL : Measurable L := measurable_of_countable L
  calc
    _ = ∫ p, L p ∂(data ν).toMeasure.map (readPattern D) := by
      rw [integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [smul_eq_mul, Measure.real, Measure.map_apply hr (measurableSet_singleton p)]
      rfl
    _ = ∫ z, L (readPattern D z) ∂(data ν).toMeasure :=
      integral_map hr.aemeasurable hL.aestronglyMeasurable
    _ = _ := by
      rw [data, ProbabilityMeasure.toMeasure_map]
      exact integral_map measurable_word.aemeasurable
        (hL.comp hr).aestronglyMeasurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Outside
end
