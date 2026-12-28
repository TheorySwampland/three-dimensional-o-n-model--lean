module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Sections

/-! Restrict the conditional Gibbs wave to measurable cells of the
square. Different labels give orthogonal interior waves at each rim. -/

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

open Split (Mask Outer Core Space Cells Nonnegative)

structure Bin (S : Mask h) (J : Type) where
  label : Outer S × Config (Core S) → J
  measurable : ∀ j, MeasurableSet {p | label p = j}

namespace Bin

variable {S : Mask h} {J : Type} (b : Bin S J)

def region (z : Outer S) (j : J) : Set (Config (Core S)) := {x | b.label (z,x) = j}

theorem region_measurable (z : Outer S) (j : J) : MeasurableSet (b.region z j) :=
  (b.measurable j).preimage measurable_prodMk_left

def piece (z : Outer S) (j : J) : Space S :=
  ((Lp.memLp ((column S).wave z)).indicator
    (b.region_measurable z j).nullMeasurableSet).toLp _

theorem piece_ae (z : Outer S) (j : J) :
    ⇑(b.piece z j) =ᵐ[prior (Core S)] (b.region z j).indicator (root S z) := by
  have he : ⇑((column S).wave z) =ᵐ[prior (Core S)] root S z := ContinuousMap.coeFn_toLp _ _
  have hs : ⇑(b.piece z j) =ᵐ[prior (Core S)] (b.region z j).indicator ((column S).wave z) :=
    MemLp.coeFn_toLp _
  exact hs.trans he.indicator

theorem orthogonal (z : Outer S) (i j : J) (hne : i ≠ j) :
    ⟪b.piece z i,b.piece z j⟫_ℝ = 0 := by
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_) (integral_zero ..)
  filter_upwards [b.piece_ae z i,b.piece_ae z j] with x hi hj
  rw [hi,hj]
  by_cases hx : x ∈ b.region z i
  · have hy : x ∉ b.region z j :=
      fun he => hne ((show b.label (z,x) = i from hx).symm.trans he)
    rw [Set.indicator_of_notMem hy,inner_zero_right]
  rw [Set.indicator_of_notMem hx,inner_zero_left]

theorem piece_measurable (j : J) : StronglyMeasurable (fun z => b.piece z j) := by
  let g := fun p : Outer S × Config (Core S) => root S p.1 p.2
  have hm : Measurable g := (by unfold g; fun_prop : Continuous g).measurable
  have : MeasurableSpace.CountablyGenerated (Config (Core S)) := BorelSpace.countablyGenerated
  have : MeasureTheory.IsSeparable (prior (Core S)) := isSeparable_of_sigmaFinite _
  refine sections (μ := prior (Core S)) (g := {p | b.label p = j}.indicator g) (hm.indicator (b.measurable j))
    fun z => ?_
  refine (b.piece_ae z j).trans (.of_forall fun x => ?_)
  by_cases hm : b.label (z,x) = j <;> simp [region,Set.indicator,g,hm]

theorem family [Fintype J] : StronglyMeasurable b.piece := by
  have : MeasurableSpace.CountablyGenerated (Config (Core S)) := BorelSpace.countablyGenerated
  have : MeasureTheory.IsSeparable (prior (Core S)) := isSeparable_of_sigmaFinite _
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : MeasurableSpace (Space S) := borel (Space S)
  have : BorelSpace (Space S) := ⟨rfl⟩
  refine Measurable.stronglyMeasurable (Measurable.of_eval fun j => ?_)
  exact (b.piece_measurable j).measurable

theorem piece_nonneg (z : Outer S) (j : J) :
    ∀ᵐ x ∂prior (Core S), 0 ≤ b.piece z j x := by
  filter_upwards [b.piece_ae z j] with x hx
  rw [hx]
  exact Set.indicator_nonneg (fun y _ => (root_pos S z y).le) x

end Bin
end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
