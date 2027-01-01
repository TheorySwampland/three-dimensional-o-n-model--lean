module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Select

/-! Sweep all arms simultaneously. The right end of a turn is read
from exactly the same sequence as the left end of the next one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
local notation "W" => X →L[ℝ] X
local notation "C" => Flow.Column X K
local notation "Y" => Flow.Seq (Flow.Column X K)

variable {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ} {u : Family ℕ X X}
    {U : Family ℕ X (Flow.Column X K)} {U₀ : (Flow.Column X K)} {V : Family ℕ X (Flow.Seq (Flow.Column X K))}
    {A : Family ℕ X (X →L[ℝ] X)} {M : Family ℕ X ((Flow.Seq (Flow.Column X K)) →L[ℝ] (Flow.Seq (Flow.Column X K)))}
    {P : Family ℕ X (Flow.Seq (X →L[ℝ] X))}

variable {V' : Family ℕ X (Flow.Seq (Flow.Column X K))}

def track (k : ℕ) (V : Family ℕ X Y) (j : ℕ) : Family ℕ X Y :=
  Move.read (stride k (k-j)) V

def current (V : Family ℕ X Y) : Family ℕ X C :=
  Move.read (Flow.Seq.eval 0) V

theorem track_next (j : ℕ) (hj : j < k) (V : Family ℕ X Y) :
    Move.read (stride k (k-(j+1))) (Move.read (advance k) V) = track k V j := by
  funext n m
  ext1 v
  change stride k (k-(j+1)) (advance k (V n m v)) = stride k (k-j) (V n m v)
  rw [stride_advance (by omega : k-(j+1) < k),show k-(j+1)+1 = k-j by omega]

theorem track_end (hk : k ≠ 0) (V : Family ℕ X Y) :
    Close l w (track k V k)
      (Move.read inject (current V) + Move.read delay (track k V 0)) := by
  refine Close.of_diag fun n j x => ?_
  unfold track
  rw [Nat.sub_self,Nat.sub_zero]
  exact stride_split hk (V n j fun _ => x)

theorem sweep (j : ℕ) (hj : j < k)
    (h : Close l w V (Series.apply (step A)
      (Move.transfer (Move.read (advance k) V') u))) :
    Close l w (track k V (j+1))
      (Series.apply (step A) (Move.transfer (track k V' j) u)) := by
  have hs := (close_read (stride k (k-(j+1))) h).trans
    (stride_action _ _ _ _)
  rw [read_transfer,track_next j hj] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
