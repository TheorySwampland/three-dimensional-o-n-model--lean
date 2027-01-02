module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Ladder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Use a common height window for every fixed-template ladder and every vacuum chain. The period and the endpoint lists are fixed independently of the measured depth. -/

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


theorem levels (F : Frame κ) (B : ℝ) :
    ∃ C ≥ B, ∀ W : ℝ, 1 ≤ W → ∀ n : ℕ, (n:ℝ) ≤ B*W →
      ∀ i j : Fin F.ends.count, height F (F.bridge i j n) ≤ C*W ∧
        height F (F.vacantChain i n) ≤ C*W := by
  let S := log 2 + (∑ i, cost F i) + ∑ j, inner F j
  have hS : 0 ≤ S := add_nonneg (add_nonneg (Real.log_nonneg one_le_two)
    (sum_nonneg fun i _ => cost_nonneg F i)) (sum_nonneg fun j _ => inner_nonneg F j)
  refine ⟨max B (S+B*log F.ratio.val),le_max_left ..,?_⟩
  intro W hw n hn i j
  have hL := Real.log_nonneg F.ratio_ge
  have hN := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hL
  have hd := cost_nonneg F i
  have he := inner_nonneg F j
  have ht : log 2 + (cost F i + inner F j + n*log F.ratio.val) ≤
      max B (S+B*log F.ratio.val) * W := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hw))
    have h₁ := le_mul_of_one_le_right hS hw
    unfold S at *
    linarith only [h₁,mul_le_mul_of_nonneg_right hn hL,
      single_le_sum (f := cost F) (fun d _ => cost_nonneg F d) (mem_univ i),
      single_le_sum (f := inner F) (fun d _ => inner_nonneg F d) (mem_univ j)]
  have hu : Fits 0 Frame.unit := by change |log 1| ≤ 0; simp
  have hv := outside F hu i n Flow.vacant
  exact ⟨((enclosed F i j n).bound (by positivity)).trans ht,
    (hv.bound (by positivity)).trans (by linarith only [ht,he])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control
end
