module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Narrow
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.StateSign
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Result

/-! F1: between any two late scales the normalized amplitude of the second charge does
not grow, summable/vanish.md (2). The two far legs are read at one point, so the limits of
arrival/ratio.md are not used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter MeasureTheory
open Ratio (Positive IsCost Transfer Steady Smooth)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The defect of a nonnegative source is positive. -/
theorem positive (h : Threshold.BoundaryState β ν) (hij : i ≠ j) : Positive i j ν :=
  fun _ f hp => Graph.State.deficit_self_nonneg h hij hp f

/-- The errors of the transfer and the drops of the flux are the costs of the scales. -/
theorem exists_cost (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ μ e : ℕ → ℝ, IsCost i j ν μ e ∧ Transfer i j ν e := by
  obtain ⟨e, h0, hs, ht⟩ := Energy.exists_transfer h hij
  obtain ⟨hF, hF0⟩ := Energy.flux_charge h hij
  set F := Radial.flux (charge i j 1 ν)
  have hd (l : ℕ) : 0 ≤ F l - F (l + 1) := sub_nonneg.mpr (hF (Nat.le_succ l))
  have hsum : Summable fun l => F l - F (l + 1) :=
    summable_of_sum_range_le (c := F 0) hd fun n => by
      rw [Finset.sum_range_sub']
      exact sub_le_self _ (hF0 n)
  refine ⟨fun l => e l + e (l + 1) + (F l - F (l + 1)), e, ⟨h0, fun l => ?_, fun l => ?_, fun l => ?_,
    hF, (hs.add ((summable_nat_add_iff 1).mpr hs)).add hsum⟩, ht⟩
  · linarith [h0 (l + 1), hd l]
  · linarith [h0 l, hd l]
  · linarith [h0 l, h0 (l + 1)]

/-- F1, for a boundary state with quadratic growth of the susceptibility. -/
theorem late (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hu : Steady i j ν) (hs : Smooth i j ν) : Combine.Late i j ν := by
  obtain ⟨μ, e, hc, ht⟩ := exists_cost h hij
  exact fun _ hε => Ratio.late_le h hij (positive h hij) hc ht hs
    (narrow h hij (Frame.frame hN h hij hq).1 hu) hu hε

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
