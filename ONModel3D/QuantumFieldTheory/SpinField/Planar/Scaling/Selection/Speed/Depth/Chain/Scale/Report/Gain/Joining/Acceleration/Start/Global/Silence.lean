module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Grade

/-! If the site set contains no insertion, only the original homogeneous source survives the reverse evolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

variable {a b c : Wide} {l j r : ℕ} {K : Kernel I Z M m} {T : Reading I Z M m}

open Precision.Shuffle (advance splitAt coefficient sign)

namespace Bound

variable (h : Bound η θ h₀ B K) (hz : ∀ a i w, K a i w = 0)
    (x : ℕ → N (Surface.State I Z M m)) (t : ℝ)

include hz

theorem silent_insert (n k i : ℕ) (μ : N W) : (h.operation n).insert k i μ = 0 := by
  simp only [operation]
  split
  · next hk =>
    apply N.ext
    intro f
    rw [Channel.push_eval,map_zero,_root_.zero_apply]
    refine Eq.trans (congrArg (N.eval _ μ) ?_) (map_zero _)
    exact Table.ext fun w => by
      change N.eval _ (loss h.room (max n h₀) k w • K _ i w) f = 0
      rw [hz,smul_zero,map_zero,_root_.zero_apply]
  rfl

theorem silent_history (n l k j : ℕ) (hj : 0 < k+j) :
    h.history x n l k j = 0 := by
  induction k generalizing j with
  | zero => simp only [history,ite_eq_right (by omega : j ≠ 0)]
  | succ k ih =>
    rw [history,Precision.Shuffle.advance,Precision.Shuffle.splitAt]
    simp only [h.silent_insert hz,ih (j+1) (by omega),map_zero,smul_zero,
      sum_const_zero,add_zero]

theorem silent (n : ℕ) : h.reverse x t n = lower η θ (x n) := by
  unfold reverse Precision.Shuffle.coefficient Precision.Shuffle.splitAt
  rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self _))]
  · simp only [Nat.sub_self,Precision.Shuffle.final,pow_zero,one_smul,splitAt,
      Nat.zero_add,range_one,sum_singleton,Precision.Shuffle.evaluate,sign,
      Nat.factorial_zero,Nat.cast_one,div_one,history_zero]
    change lower η (Start.width h.room (max n h₀) 0) (x n) = _
    rw [width_zero]
  intro l hl hne
  have he := mem_range.mp hl
  change Precision.Shuffle.final t (h.terminal n) (h.history x n l) (n-l) = 0
  rw [Precision.Shuffle.final,Precision.Shuffle.splitAt]
  refine smul_eq_zero_of_right _ (sum_eq_zero fun k hk => ?_)
  rw [Precision.Shuffle.evaluate,h.silent_history hz x n l k _ (by omega),
    map_zero,smul_zero]

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
