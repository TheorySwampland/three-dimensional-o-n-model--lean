module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Extract
import Mathlib.Tactic.Positivity

/-! Recover the normalized coefficients of the common finite graph from value comparisons on a single ball of radius w. The required error exponent is fixed before the graph depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1200000

open Filter Asymptotics Meet Finset
open Selection.Path Selection.Path.Series
open Actual.Update.Power (weight weightCost weight_power)
open scoped Topology

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {m k N : ℕ}

variable {P Q : ℕ → ℕ → Family ℕ X E}

def Values (l : Filter ℕ) (w : ℕ → ℝ) (d : ℕ → X)
    (P Q : ℕ → ℕ → Family ℕ X E) :=
  ∀ B M : ℕ, ∀ᶠ D in atTop, ∀ᶠ m : ℕ in atTop, ∀ᶠ s in l,
    ∀ y, ‖y‖ ≤ w s →
      ‖(Q B D s).partialSum (m+1) y - (P B D s).partialSum (m+1) (d s+y)‖ ≤ w s^M

theorem difference (P Q : Family ℕ X E) (d : ℕ → X) (s m : ℕ) (y : X) :
    (Q s - Move.rebase P d m s).partialSum (m+1) y =
      (Q s).partialSum (m+1) y - (P s).partialSum (m+1) (d s+y) := by
  have h := Move.rebase_jet P d (fun _ => y) m s
  change (Move.rebase P d m s).partialSum (m+1) y = _ at h
  change _ = _ - jet P m (fun i => d i+y) s
  rw [← h]
  simp only [FormalMultilinearSeries.partialSum,FormalMultilinearSeries.sub_apply,
    _root_.sub_apply,sum_sub_distrib]

theorem Values.common (h : Values l w d P Q) (hw : PositiveScale l w) :
    Move.Common l w d P Q := by
  intro k N
  refine .of_forall fun B => ?_
  filter_upwards [h B (N+k)] with D hD
  filter_upwards [hD,eventually_ge_atTop k] with m hm hk
  apply IsBigO.of_bound ((m+1:ℝ)^k * weightCost m k)
  filter_upwards [tendsto_fst.eventually hm,tendsto_fst.eventually hw.pos] with t ht hs
  rw [Real.norm_of_nonneg (pow_pos hs N).le]
  have hd : ‖Move.direction t‖ ≤ 1 := by
    by_cases h : t.2 = 0
    · simp [Move.direction,h]
    exact (NormedSpace.norm_normalize h).le
  refine extract_bound (Q B D t.1 - Move.rebase (P B D) d m t.1)
    (Move.direction t) hk (w t.1) hs hd ?_
  intro y hy
  rw [difference]
  exact ht y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
