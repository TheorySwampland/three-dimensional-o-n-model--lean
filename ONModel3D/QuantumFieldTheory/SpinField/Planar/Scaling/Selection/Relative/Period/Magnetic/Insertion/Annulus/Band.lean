module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Admissible
import Mathlib.Tactic.Linarith

/-! Half-open radial shells and the change of variables at a magnetic center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

open Filter MeasureTheory
open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (integral_shift_scale)
open QFTInfra.Foundation (radius)
open Stress.Geometry (continuous_radius radius_smul)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Vector} {a b c d B R : ℝ}


def band (x : Vector) (a b : ℝ) := {y | a ≤ radius (y-x) ∧ radius (y-x) < b}

theorem band_measurable (x : Vector) (a b : ℝ) : MeasurableSet (band x a b) :=
  (continuous_radius.comp (continuous_id.sub continuous_const)).measurable measurableSet_Ico

theorem band_disjoint (h : b ≤ c) : Disjoint (band x a b) (band x c d) :=
  Set.disjoint_left.mpr fun _ hy hz => (not_lt.mpr (h.trans hz.1)) hy.2

omit [NormedSpace ℝ E] in
theorem band_integrable {f : Vector → E}
    (hf : ∀ y, a ≤ radius (y-x) → radius (y-x) ≤ b → ContinuousAt f y) :
    IntegrableOn f (band x a b) := by
  let U : Set Vector := {y | a ≤ radius (y-x) ∧ radius (y-x) ≤ b}
  have hg : Continuous (fun y => radius (y-x)) :=
    continuous_radius.comp (continuous_id.sub continuous_const)
  have hc : IsCompact U :=
    (isCompact_closedBall x b).of_isClosed_subset
      ((isClosed_le continuous_const hg).inter (isClosed_le hg continuous_const))
      fun y hy => by
        rw [Metric.mem_closedBall,dist_eq_norm]
        exact (norm_le_radius _).trans hy.2
  have hu : ContinuousOn f U := fun y hy => (hf y hy.1 hy.2).continuousWithinAt
  exact (hu.integrableOn_compact hc).mono_set fun _ hy => ⟨hy.1,hy.2.le⟩

theorem band_change (hc : 0 < c) (x : Vector) (a b : ℝ) (f : Vector → E) :
    (∫ y in band x (c*a) (c*b), f y) =
      ∫ z in band 0 a b, c^3 • f (x + c • z) := by
  rw [← integral_indicator (band_measurable _ _ _),integral_shift_scale _ x hc,
    ← integral_smul,← integral_indicator (band_measurable _ _ _)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have he : x + c • z ∈ band x (c*a) (c*b) ↔ z ∈ band 0 a b := by
    simp only [band,Set.mem_ofPred_eq,add_sub_cancel_left,sub_zero,radius_smul hc.le,
      mul_le_mul_iff_right₀ hc,mul_lt_mul_iff_right₀ hc]
  dsimp only
  by_cases h : z ∈ band 0 a b
  · rw [Set.indicator_of_mem (he.mpr h),Set.indicator_of_mem h]
  rw [Set.indicator_of_notMem (he.not.mpr h),Set.indicator_of_notMem h,smul_zero]

theorem band_shift (x : Vector) (a b : ℝ) (f : Vector → E) :
    (∫ y in band x a b, f y) = ∫ z in band 0 a b, f (x+z) := by
  simpa only [one_mul,one_smul,one_pow] using band_change one_pos x a b f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
