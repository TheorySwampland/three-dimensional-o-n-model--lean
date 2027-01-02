module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Calibrate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Average only after the local predictions have been compared to each actual translated parent reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare

open Finset PowerSeries WordJet
open Lag (Terminal band budget fraction observed compare_terminal mean_parent)
open scoped Classical

variable {Ω κ I Y : Type} [Fintype Ω] [Fintype κ] [Fintype I] [Fintype Y]
    {S : I → System Ω κ} {B R : ℝ} {X : I → Ω → Direction}
    {N k : ℕ} {ρ F A L Z η T M J : ℝ}

variable [Nonempty Y]

omit [Fintype I] in
theorem parent (v : I → ℝ) (w : Y → ℝ) (y : Y → I) (current target : ℝ)
    (hc : ∀ i, |v i-current| ≤ F)
    (hp : ∀ j, |v (y j)-w j| ≤ A)
    (ht : |(∑ j, w j)-Fintype.card Y * target| ≤ Fintype.card Y * M) :
    |current-target| ≤ F+A+M := by
  refine mean_parent w (fun j => ?_) ht
  simpa only [sub_add_sub_cancel] using
    (abs_add_le (current-v (y j)) (v (y j)-w j)).trans
      (add_le_add ((abs_sub_comm ..).trans_le (hc (y j))) (hp j))

omit [Fintype κ] [Fintype I] in
theorem measured_parent (S : I → System Ω κ) (X : I → Ω → Direction)
    (y : Y → I) (O : I → Ω → Direction) (raw : Ω → Direction)
    (B R current target : ℝ) (n k : ℕ)
    (hc : ∀ j, |current-coeff k (observed (S (y j)) B R (O (y j)) (X (y j)) n)| ≤ F)
    (hp : ∀ j, |coeff k (observed (S (y j)) B R (O (y j)) (X (y j)) n) -
      coeff k (observed (S (y j)) B R raw (X (y j)) n)| ≤ J)
    (ht : |(∑ j, coeff k (observed (S (y j)) B R raw (X (y j)) n)) -
      Fintype.card Y * target| ≤ Fintype.card Y * M) :
    |current-target| ≤ F+J+M := by
  exact mean_parent _ (fun j => (abs_sub_le _ _ _).trans (add_le_add (hc j) (hp j))) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
