module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Definition
public import UniqueCFT.Entropy.StatePin
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.StatisticalMechanics.Window
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The finite-volume comparison is uniform in the number of digits
read from a fixed physical plane record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Volume

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Scaling.Equator.Plane
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open UniqueCFT.Entropy (readPattern)
open scoped Topology BigOperators

private theorem sum_data_eq_integral (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : Finset Bit)
    (f : UniqueCFT.Entropy.Pattern s → ℝ) :
    (∑ p : UniqueCFT.Entropy.Pattern s, UniqueCFT.Entropy.weight (data ν) p * f p) =
      ∫ σ, f (readPattern s (word σ)) ∂ν.toMeasure := by
  have hr : Measurable (readPattern s) := Measurable.of_eval fun _ => measurable_pi_apply _
  have hf : Measurable f := measurable_of_countable f
  calc
    _ = ∫ p, f p ∂(data ν).toMeasure.map (readPattern s) := by
      rw [integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [smul_eq_mul, Measure.real, Measure.map_apply hr (measurableSet_singleton p)]
      rfl
    _ = ∫ z, f (readPattern s z) ∂(data ν).toMeasure :=
      integral_map hr.aemeasurable hf.aestronglyMeasurable
    _ = _ := by
      rw [data, ProbabilityMeasure.toMeasure_map]
      exact integral_map measurable_word.aemeasurable (hf.comp hr).aestronglyMeasurable

/-- The volume threshold depends on the plane region and tolerance and can
be used for all bounded tests at every digit depth. -/
theorem eventually_digits {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (M : Finset UniqueCFT.Entropy.Sweep.Site)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (f : UniqueCFT.Entropy.Pattern (block k M) → ℝ),
      (∀ p, |f p| ≤ 4) →
      |(∑ p, UniqueCFT.Entropy.weight (data (sample n)) p * f p) - (∑ p, UniqueCFT.Entropy.weight (data ν) p * f p)| ≤ ε := by
  let W := M.image place
  have hs : Tendsto sample atTop (𝓝 ν) := by
    rw [free_unique hν free_at_chi]
    exact XY.tendsto_freeLaw betaChi_pos.le eventually_subset_box
  have h := eventually_forall_volume_window (N := 2) (Ω := box)
    (a := fun _ : ℕ => betaChi) (b := fun _ => 0) (σ := fun _ => XY.aligned)
    tendsto_const_nhds eventually_subset_box hs W 4 hε
  filter_upwards [h] with n hn k f hf
  let F (η : Pattern 2 W) := f (readPattern (block k M) (word (fillRegion W XY.aligned η)))
  have hr : Measurable (readPattern (block k M)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hm : Measurable F :=
    (measurable_of_countable f).comp (hr.comp (measurable_word.comp (continuous_fill W _).measurable))
  have he (σ : SpinConfiguration 2) :
      F (fun i => σ i.val) = f (readPattern (block k M) (word σ)) := by
    apply congrArg f
    funext i
    have hi : place i.val.1 ∈ W :=
      Finset.mem_image_of_mem _ (Finset.mem_product.mp i.property).1
    change digit i.val.2 (fillRegion W XY.aligned (fun j => σ j.val) (place i.val.1)) =
      digit i.val.2 (σ (place i.val.1))
    rw [fillRegion, dite_eq_left hi]
  have ht := hn F hm fun η => by simpa only [Real.norm_eq_abs] using hf _
  rw [sum_data_eq_integral, sum_data_eq_integral]
  simpa only [he, Real.norm_eq_abs, sample, XY.freeLaw] using ht.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Volume
end
