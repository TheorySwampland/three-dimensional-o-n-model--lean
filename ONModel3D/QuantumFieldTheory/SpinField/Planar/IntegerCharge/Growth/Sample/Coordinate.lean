module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Definition
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! The lattice laws themselves provide countably many reference points.
Truncated distances to their Hermite projections separate all tail limits
and are continuous as limits of bounded real observations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample

open Filter MeasureTheory TopologicalSpace
open Scaling (LatticeFamily)
open Scaling.Collision (UnitFn)
open Scaling.FirstZero.Return (Tail continuous_limit)
open Scaling.FirstZero.Orbit (Snapshot lawAt)
open scoped Topology

private theorem distances {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y]
    {a : ℕ → Y} {G : Tail → Y} (h : ∀ U : Tail, Tendsto a (U.val : Filter ℕ) (𝓝 (G U))) :
    ∃ B : ℕ → Tail → ℝ, (∀ k, Continuous (B k)) ∧
      ∀ U V : Tail, (∀ k, B k U = B k V) → G U = G V := by
  let := metrizableSpaceMetric Y
  let B (k : ℕ) (U : Tail) := min (dist (G U) (a k)) 1
  refine ⟨B,fun k => ?_,fun U V he => ?_⟩
  · let b (n : ℕ) := min (dist (a n) (a k)) 1
    have hb : ∀ᶠ n in atTop, |b n| ≤ 1 := Eventually.of_forall fun n => by
      rw [abs_of_nonneg (show 0 ≤ b n from le_min dist_nonneg zero_le_one)]
      exact min_le_right _ _
    refine (continuous_limit hb).congr fun U => ?_
    exact (((h U).dist (tendsto_const_nhds (x := a k))).min
      (tendsto_const_nhds (x := (1:ℝ)))).limUnder_eq
  · have ht (W : Tail) : Tendsto (fun k => B k W) (U.val : Filter ℕ)
        (𝓝 (min (dist (G W) (G U)) 1)) :=
      (tendsto_const_nhds.dist (h U)).min tendsto_const_nhds
    have ha := tendsto_nhds_unique ((ht U).congr he) (ht V)
    rw [dist_self,min_eq_left zero_le_one] at ha
    by_contra hn
    exact (lt_min (dist_pos.mpr (Ne.symm hn)) zero_lt_one).ne ha

theorem coordinate {ν : History.State} {S : LatticeFamily} {z : UnitFn} {F : Tail → FieldLaw 2}
    (h : ∀ U, Snapshot ν S z (F U) U) :
    ∃ B : ℕ → Tail → ℝ, (∀ k, Continuous (B k)) ∧
      ∀ U V : Tail, (∀ k, B k U = B k V) → F U = F V := by
  have hp := ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
  obtain ⟨B,hB,hs⟩ := distances
    (a := fun n => (lawAt ν S z n).map OrderedPhase.fieldCoordinates)
    (G := fun U => (F U).map OrderedPhase.fieldCoordinates)
    (fun U => (hp.tendsto _).comp (h U).limit.1)
  exact ⟨B,hB,fun U V he => OrderedPhase.fieldLaw_ext_of_coordinates
    (congrArg ProbabilityMeasure.toMeasure (hs U V he))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample
