module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Column
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! A jointly measurable scalar density with square-integrable
slices gives a strongly measurable family of interior vectors. -/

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

namespace Gibbs

open TopologicalSpace

private theorem by_distance {A E : Type} [MeasurableSpace A] [MetricSpace E]
    [SecondCountableTopology E] {f : A → E} (h : ∀ x, Measurable fun z => dist (f z) x) :
    StronglyMeasurable f := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let B := {s : Set E | ∃ x r, s = Metric.ball x r}
  have hb : IsTopologicalBasis B := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x s hx hs => ?_
    · rintro _ ⟨x,r,rfl⟩
      exact Metric.isOpen_ball
    obtain ⟨r,hr,he⟩ := Metric.isOpen_iff.mp hs x hx
    exact ⟨_,⟨x,r,rfl⟩,Metric.mem_ball_self hr,he⟩
  refine Measurable.stronglyMeasurable ?_
  change Measurable[_,borel E] f
  rw [hb.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro _ ⟨x,r,rfl⟩
  exact measurableSet_lt (h x) measurable_const

theorem sections {A X : Type} [MeasurableSpace A] [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [IsSeparable μ]
    {v : A → Lp ℝ 2 μ} {g : A × X → ℝ} (hg : Measurable g)
    (he : ∀ a, ⇑(v a) =ᵐ[μ] fun x => g (a,x)) : StronglyMeasurable v := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  refine by_distance fun w => ?_
  let G := fun z : A × X => (g z - w z.2)^2
  have hm : Measurable G := (hg.sub ((Lp.stronglyMeasurable w).measurable.comp
    measurable_snd)).pow_const 2
  have hd (a : A) : dist (v a) w = Real.sqrt (∫ x, G (a,x) ∂μ) := by
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg (v a - w)),
      ← real_inner_self_eq_norm_sq,L2.inner_def]
    refine congrArg Real.sqrt (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (v a) w,he a] with x hx ha
    rw [Real.inner_apply,hx,Pi.sub_apply,ha]
    exact (sq _).symm
  simp_rw [hd]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.sqrt

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
