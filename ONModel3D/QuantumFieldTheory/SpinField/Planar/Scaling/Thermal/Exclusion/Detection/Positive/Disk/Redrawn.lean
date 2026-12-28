module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Entropy

/-! The joint angular law after one independent core redraw
from its true conditional marginal at the retained rim. -/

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

open Split (Mask Core Base Outer separate paste radial density rim trial readings)

variable (S : Mask h)

open scoped ENNReal

abbrev Pair := SpinConfiguration 2 × Config (Core S)

def overwrite : C(Pair S,SpinConfiguration 2) :=
  ⟨fun p => replace S p.1 p.2,(paste S).continuous.comp
    (((retain S).continuous.comp continuous_fst).prodMk continuous_snd)⟩

def likelihood : C(Pair S,ℝ) :=
  ⟨fun p => root S (view S p.1).1 p.2 ^ 2,
    ((((root S).continuous.comp (view S).continuous.fst).comp continuous_fst).eval
      continuous_snd).pow 2⟩

def redrawn : Measure (SpinConfiguration 2) :=
  ((vacuum.prod (prior (Core S))).withDensity (fun p =>
    ENNReal.ofReal (likelihood S p))).map (overwrite S)

theorem redrawn_apply {s : Set (SpinConfiguration 2)} (hs : MeasurableSet s) :
    redrawn S s = ENNReal.ofReal (∫ σ, redraw S s σ ∂vacuum) := by
  let t := (overwrite S) ⁻¹' s
  have ht : MeasurableSet t := hs.preimage (overwrite S).continuous.measurable
  have hi : Integrable (likelihood S) (vacuum.prod (prior (Core S))) :=
    (likelihood S).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hn (p : Pair S) : 0 ≤ likelihood S p := sq_nonneg _
  rw [redrawn,Measure.map_apply (overwrite S).continuous.measurable hs,withDensity_apply _ ht,
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict (.of_forall hn),
    ← integral_indicator ht,integral_prod _ (hi.indicator ht)]
  refine congrArg ENNReal.ofReal (integral_congr_ae (.of_forall fun σ => ?_))
  rw [redraw,← integral_indicator (hs.preimage (replace S σ).continuous.measurable)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hm : replace S σ x ∈ s <;> simp [t,show overwrite S (σ,x) = replace S σ x from rfl,likelihood,hm]

theorem redraw_univ (σ : SpinConfiguration 2) : redraw S Set.univ σ = 1 := by
  rw [redraw,Set.preimage_univ,Measure.restrict_univ,
    ← FixedCenter.Large.Projection.norm_lift_sq,root_norm,one_pow]

instance : IsProbabilityMeasure (redrawn S) where
  measure_univ := by
    rw [redrawn_apply S MeasurableSet.univ]
    simp [redraw_univ]

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
