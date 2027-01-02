module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Chess.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Chess.Copy
import Mathlib.Tactic.Linarith

/-! Peel each occupied layer while all the later insertions are still present. The strip charge of a reflected pair is computed in the same ensemble. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Chess

variable {α : Type*} {r : α → α} {A : List α → ℝ} (h : Board r A)

def middle (r : α → α) (A : List α → ℝ) (w v : List α) (m : ℕ) :=
  A (turn r v ++ (extend w m ++ v))

def rate (r : α → α) (A : List α → ℝ) (x : α) :=
  pressure (paired A [r x,x]) / 4

include h

theorem Board.copies {w : List α} (hw : turn r w = w) (v : List α) :
    Copies (paired A w) (middle r A w v) := by
  refine ⟨h.strip hw,fun m _ => ?_,?_⟩
  · have ht := h.reflect (turn r v) (extend w m ++ v)
    rw [h.twice_turn,turn_append,turn_extend r hw] at ht
    simp only [middle,Nat.mul_comm 2,Nat.mul_two,extend_add,extend,List.nil_append,
      List.append_assoc] at ht ⊢
    exact ht
  obtain ⟨C,hC⟩ := h.ends v
  obtain ⟨D,hD⟩ := h.ends (turn r v)
  refine ⟨C+D,fun m _ => ?_⟩
  unfold middle paired
  linarith only [(hD (extend w (2*m) ++ v)).2,(hC (extend w (2*m))).1]

theorem Board.peel (x : α) (v : List α) :
    A (turn r (x :: v) ++ (x :: v)) ≤ A (turn r v ++ v) + 2*rate r A x := by
  have hx : turn r [r x,x] = [r x,x] := by
    change [r x,r (r x)] = _
    rw [h.twice x]
  have hc := (h.copies hx v).center
  simp only [middle,extend,List.append_nil,List.nil_append,List.cons_append] at hc
  change A (turn r ([x] ++ v) ++ (x :: v)) ≤ _
  rw [turn_append,List.append_assoc]
  change A (turn r v ++ r x :: x :: v) ≤ _
  unfold rate
  linarith only [hc]

theorem Board.layers (w v : List α) :
    A (turn r (w ++ v) ++ (w ++ v)) ≤
      A (turn r v ++ v) + 2*(w.map (rate r A)).sum := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.cons_append,List.map_cons,List.sum_cons]
    linarith only [h.peel x (w ++ v),ih]

theorem Board.finite (w u v : List α) :
    A (u ++ (w ++ v)) ≤
      (A (u ++ turn r u) + A (turn r v ++ v)) / 2 + (w.map (rate r A)).sum := by
  linarith only [h.reflect u (w ++ v),h.layers w v]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Chess
end
