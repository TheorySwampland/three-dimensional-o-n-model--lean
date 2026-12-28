module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Density

/-! A core redraw leaves all rim and exterior observations
unchanged, both pointwise and in distribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Mixture

open Split (Mask Core Base Outer Rim separate paste)
open CenterPlane (observed observed_le)
open scoped ENNReal

variable (S : Mask h)

def band : Set Site := Set.range (fun i : Rim S => i.val.val)

def kept : Set Site := exterior h ∪ band S

theorem band_subset : band S ⊆ kept S := Set.subset_union_right

theorem kept_plane : kept S ⊆ plane 0 := by
  rintro i (hi | ⟨j,rfl⟩)
  · exact hi.1
  exact (Finset.mem_filter.mp j.val.property).2

theorem fixed (σ : Angle) (x : Config (Core S)) :
    ∀ i ∈ kept S, replace S σ x i = σ i := by
  rintro i (hi | ⟨j,rfl⟩)
  · change fillRegion (square h) σ _ i = σ i
    rw [fillRegion,dite_eq_right (show i ∉ square h from hi.2)]
  exact congrArg (fun z => z.1 j) (view_paste S (retain S σ) x)

theorem unchanged {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {f : Angle → Y} (hf : Measurable[observed 2 (kept S)] f) (σ : Angle)
    (x : Config (Core S)) : f (replace S σ x) = f σ :=
  CenterPlane.dependsOn_of_observed hf (fixed S σ x)

theorem law_eq {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {f : Angle → Y} (hf : Measurable[observed 2 (kept S)] f) :
    (redrawn S).map f = vacuum.map f := by
  have hm := hf.mono (observed_le _ _) le_rfl
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs,Measure.map_apply hm hs,redrawn_apply S (hm hs)]
  have he (σ : Angle) : redraw S (f ⁻¹' s) σ = (f ⁻¹' s).indicator (fun _ => (1:ℝ)) σ := by
    have hu : replace S σ ⁻¹' (f ⁻¹' s) = if f σ ∈ s then Set.univ else ∅ := by
      ext x
      by_cases hσ : f σ ∈ s <;> simp [unchanged S hf,hσ]
    by_cases hσ : f σ ∈ s
    · rw [redraw,hu,ite_eq_left hσ,Set.indicator_of_mem (show σ ∈ f ⁻¹' s from hσ)]
      simpa only [redraw,Set.preimage_univ] using redraw_univ S σ
    rw [redraw,hu,ite_eq_right hσ,Set.indicator_of_notMem (show σ ∉ f ⁻¹' s from hσ)]
    simp
  simp only [he,integral_indicator (hm hs),setIntegral_const,smul_eq_mul,mul_one,
    measureReal_def,ENNReal.ofReal_toReal (measure_ne_top vacuum (f ⁻¹' s))]

end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
