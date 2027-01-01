module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Runner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Addition
import Mathlib.Tactic.Positivity

/-! A stationary extra kernel enters only at the constant
coefficient. Its original allowance is retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network Network.Flow
open Start.Local (Coefficients)
open Start.Local.Coefficients (Values)

open Support (Fiber)
open Precision.Seed (Bare)
open Precision.Seed.Bare (Rooted)
open Precision.Count (Connected)
open Letter.Period.Magnetic (N)
open Start.Local (Row)
open scoped Classical
variable {κ ι : Type} {F : Frame κ} {u r H C B K t c δ : ℝ} {η θ : Wide}
    {X : Finset Site}
set_option maxHeartbeats 160000


def silent (A : Bare F u r X η θ B) : Bare F u r X η θ B where
  one := A.one
  room := A.room
  run _ _ _ := 0
  test _ _ _ := measurable_const
  cost _ _ _ i w := by
    rw [norm_zero]
    exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Start.cost_nonneg _ _))
      (pow_nonneg (zero_le_one.trans A.one) _)

def empty (I : Rooted F u r H η θ B) : Rooted F u r H η θ B where
  kernel X h h₀ := silent (I.kernel X h h₀)
  located X h h₀ := by
    intro a i w f _
    simp only [silent,map_zero,_root_.zero_apply]

theorem empty_run (I : Rooted F u r H η θ B) (h : Connected H X)
    (a : Wide) (j : ℕ) (w : Fiber F u r X) :
    ((empty I).atSupport X h).run a j w = 0 := by
  simp only [Rooted.atSupport,Bare.relocate,empty,silent,map_zero]

def fixed (I : Rooted F u r H η θ B) (k : ℕ) := if k = 0 then I else empty I

theorem fixed_runs (I : Rooted F u r H η θ B) (t : ℝ) : Runs (fixed I) I t := by
  intro X h a j w
  refine (hasSum_ite_eq (0:ℕ) ((I.atSupport X h).run a j w)).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn,fixed]
  simp [fixed,hn,empty_run]

theorem Runs.add {P : ℕ → Rooted F u r H η θ B} {Q : ℕ → Rooted F u r H η θ K}
    {I : Rooted F u r H η θ B} {J : Rooted F u r H η θ K}
    (h : Runs P I t) (g : Runs Q J t) : Runs (fun k => (P k).add (Q k)) (I.add J) t := by
  intro X hx a j w
  simp only [Rooted.add_run,smul_add]
  exact (h X hx a j w).add (g X hx a j w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
