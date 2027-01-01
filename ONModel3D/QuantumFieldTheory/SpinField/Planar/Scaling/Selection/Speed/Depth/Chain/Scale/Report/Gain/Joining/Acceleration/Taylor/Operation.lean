module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Estimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use one sequence coordinate for each power of the moving
center. The relaxation is independent of that center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Acceleration.Bundle (Sheet get repeatAlong)
open Letter.Period.Magnetic.Recovery.Local
variable {t C : ℝ} {n k : ℕ}

open Start (Operation Recipe)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {l i : ℕ}


def operation (D : ℕ → Operation G) : Operation (Sheet ℕ G) where
  relax k := repeatAlong id ((D 0).relax k)
  insert k i := insert (fun r => (D r).insert k i)

def recipe (R : ℕ → Recipe V G E) : Recipe V (Sheet ℕ G) (Sheet ℕ E) where
  seed l := (put G).compContinuousMultilinearMap ((R 0).seed l)
  run n := operation (fun r => (R r).run n)
  read n k := repeatAlong id ((R 0).read n k)


theorem expense {D : ℕ → Operation G} (h : ∀ r, (D r).Expense n C) :
    (operation D).Expense n (2*C) where
  one := (h 0).one.trans (le_mul_of_one_le_left (zero_le_one.trans (h 0).one) one_le_two)
  relax k hk := (Bundle.repeat_bound _ _).trans ((h 0).relax k hk)
  insert k hk i := by
    refine (insert_norm (A := fun r => (D r).insert k i)
      (fun r => (h r).insert k hk i)).trans ?_
    have hc := (h 0).one
    rw [mul_pow,mul_left_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two (Nat.succ_ne_zero _)) (by positivity)

theorem cost {R : ℕ → Recipe V G E} (h : ∀ r, (R r).Cost n C) :
    (recipe R).Cost n (2*C) := by
  have hc := (h 0).one
  have hs : C ≤ 2*C := le_mul_of_one_le_left (zero_le_one.trans hc) one_le_two
  refine ⟨hc.trans hs,fun l => ?_,fun k hk => expense (fun r => (h r).run k hk),
    fun k hk j hj => (Bundle.repeat_bound _ _).trans ((h 0).read k hk j hj)⟩
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) put_norm).trans
      (((h 0).seed l).trans (pow_le_pow_left₀ (zero_le_one.trans hc) hs _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
