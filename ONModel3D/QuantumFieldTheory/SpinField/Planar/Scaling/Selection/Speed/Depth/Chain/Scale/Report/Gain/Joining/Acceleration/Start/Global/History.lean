module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Natural
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Read

/-! Recursively differentiate the initial graph in the normalized chart. At every lower total degree the charged history is recovered by changing only the terminal width. -/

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

open Letter.Period.Magnetic.Initial (Tested)
namespace Bound
variable (h : Bound η θ h₀ B K)

open Precision.Shuffle (advance follows splitAt coefficient sign)
variable (x : ℕ → N (Surface.State I Z M m)) (t : ℝ)

def history (n l : ℕ) : ℕ → ℕ → N W
  | 0 => fun j => if j = 0 then x l else 0
  | k+1 => advance (h.operation n) k (history n l k)

theorem follows_history (n l : ℕ) : follows n (h.operation n) (h.history x n l) :=
  fun _ _ _ => by rw [history]

theorem history_zero (n l : ℕ) : h.history x n l 0 0 = x l := by
  simp only [history,↓reduceIte]

theorem history_lower (hd : Natural η θ K) (hl : l ≤ n) (hk : k ≤ l) (r j : ℕ) :
    lower (h.level l k) (h.level n k) (h.history x n r k j) = h.history x l r k j := by
  induction k generalizing j with
  | zero => simp only [history,level,width_zero,lower_same]
  | succ k ih =>
    simp only [history,advance,splitAt,map_add,map_smul,map_sum]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => ?_)
    · rw [h.lower_relax hl hk,ih (Nat.le_of_succ_le hk)]
    rw [h.lower_insert hd hl hk,ih (Nat.le_of_succ_le hk)]

def terminal (n k : ℕ) : N W →ₗ[ℝ] N W :=
  (lower η (h.level n k)).toLinearMap

def reverse (l : ℕ) := coefficient t (h.terminal l) (h.history x l) l

theorem terminal_history (hd : Natural η θ K) (hl : l ≤ n) (hk : k ≤ l) (r j : ℕ) :
    h.terminal n k (h.history x n r k j) = h.terminal l k (h.history x l r k j) := by
  rw [← h.history_lower x hd hl hk r j]
  exact (lower_trans (width_lower ..) (h.level_le hl hk) _).symm

theorem recovered (hd : Natural η θ K) (hl : l ≤ n) :
    coefficient t (h.terminal n) (h.history x n) l = h.reverse x t l := by
  unfold reverse coefficient
  refine Precision.Shuffle.congr fun a b hab => ?_
  unfold Precision.Shuffle.final
  refine congrArg (_ • ·) (Precision.Shuffle.congr fun i j hij => ?_)
  rw [Precision.Shuffle.evaluate,Precision.Shuffle.evaluate,
    h.terminal_history x hd hl (by omega : i ≤ l)]

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
