module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Launch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The initial cell count may grow linearly with the number of common ancestor scales. No price proportional to the full trial depth is necessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Joining.Precision.Partition (next count_next added_next free free_disjoint)
open scoped Classical Topology

namespace Launch

variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {T : Tilt A} {f : Test A} {s B c : ℝ} {m a : ℕ}
    (x : Launch T f s B c m a)

theorem price (t : ℂ) :
    sumRate x.L (x.C*‖t‖) 0 x.depth * (↑(x.D*(a+1)):ℝ) ≤ B * ‖t‖ * (a+1:ℝ) := by
  have hp := (Real.exp_pos _).le.trans x.rate
  refine (mul_le_mul_of_nonneg_right (sumRate_le (by positivity) _ _) (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right x.cost (norm_nonneg t)) (by positivity : 0 ≤ (a+1:ℝ)))
  ring

theorem cut [MeasurableSingletonClass A] (hc : c ≤ log 2 / 4) :
    Cut s B c m a (T.mean ∅ f) x.keepValue := by
  refine ⟨x.smooth,fun t ht => ⟨_,_,x.price t,?_⟩⟩
  have hp := (Real.exp_pos _).le.trans x.rate
  have hs : ‖t‖ ≤ s := by simpa only [dist_zero_right] using (Metric.mem_ball.mp ht).le
  refine (x.layers t ht).start hc (by positivity) ?_ x.count
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans x.small

end Launch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
end
