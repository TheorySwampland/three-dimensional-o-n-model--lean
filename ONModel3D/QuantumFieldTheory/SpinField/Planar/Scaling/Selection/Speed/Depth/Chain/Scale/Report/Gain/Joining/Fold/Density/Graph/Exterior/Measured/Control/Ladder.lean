module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! For the normalized ladder, intermediate marks start at the long ratio and the outer template lies exactly at the final power. Include the zero-step case in the same formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control

open Finset Network Network.Flow
open Flow.Mark (Book Space)
open Flow.Mark.Book (sphere)
open Fold.Time (height extent Fits Enclosed)
open Real (exp log)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {w : Flow.Family} {q : Sphere}
    {R B W : ℝ} {n : ℕ}

def inner (F : Frame κ) (i : Fin F.ends.count) :=
  Time.fixedCost (F.ends.inner i) F.ends.unit

theorem inner_nonneg (F : Frame κ) (i : Fin F.ends.count) : 0 ≤ inner F i :=
  Time.fixedCost_nonneg ..

theorem enclosed (F : Frame κ) (i j : Fin F.ends.count) (n : ℕ) :
    Enclosed F (cost F i + inner F j + n*log F.ratio.val) 0 (F.bridge i j n) := by
  have hu : Fits 0 Frame.unit := by change |log 1| ≤ 0; simp
  have hl := hu.template F (F.ends.inner j) F.ends.unit
  have hi := cost_nonneg F i
  have hj := inner_nonneg F j
  have hr := Real.log_nonneg F.ratio_ge
  cases n with
  | zero =>
    rw [Frame.bridge_zero,Nat.cast_zero,zero_mul,add_zero]
    exact ((hu.template F (F.ends.outer i) F.ends.unit).mono (add_le_add le_rfl hj)).join
      (hl.mono (by change inner F j + 0 ≤ cost F i + inner F j; linarith only [hi]))
  | succ n =>
    have hv : Fits (log F.ratio.val) (0,F.ratio) := (abs_of_nonneg hr).le
    have ht : Fits ((n+1:ℕ)*log F.ratio.val) (0,F.summit F.ratio n) := by
      change |log (F.summit F.ratio n).val| ≤ _
      rw [Frame.summit_ratio,Real.log_pow,abs_of_nonneg
        (mul_nonneg (Nat.cast_nonneg _) hr)]
    rw [Frame.bridge_succ]
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr
    refine ((annuli F hv n).mono ?_).join ((ht.template F (F.ends.outer i)
      F.ends.unit).mono ?_) |>.join (hl.mono ?_)
    · push_cast
      linarith only [hi,hj]
    · exact add_le_add (le_add_of_nonneg_right hj) le_rfl
    change inner F j + 0 ≤ _
    push_cast
    linarith only [hi,hr,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control
end
