module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Chess.Pressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reflect finite sequences of layers and read their paired strip pressures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Chess

variable {α : Type*} (r : α → α)

def turn (v : List α) : List α := v.reverse.map r

def extend (v : List α) : ℕ → List α
  | 0 => []
  | n + 1 => v ++ extend v n

def paired (A : List α → ℝ) (v : List α) (n : ℕ) := A (extend v (2*n))

/-- Reflection positivity after taking the logarithm. Each fixed end of a strip
can be removed with a bound independent of the rest of the strip. -/
structure Board (A : List α → ℝ) : Prop where
  twice : Function.Involutive r
  empty : A [] = 0
  reflect : ∀ u v, 2*A (u ++ v) ≤ A (u ++ turn r u) + A (turn r v ++ v)
  ends : ∀ u, ∃ C, ∀ v, A (v ++ u) ≤ A v + C ∧ A (u ++ v) ≤ A v + C

theorem turn_append (u v : List α) : turn r (u ++ v) = turn r v ++ turn r u := by
  simp only [turn,List.reverse_append,List.map_append]

theorem extend_add (v : List α) (n m : ℕ) :
    extend v (n+m) = extend v n ++ extend v m := by
  induction n with
  | zero => simp [extend]
  | succ n ih => rw [Nat.succ_add,extend,ih,extend,List.append_assoc]

theorem turn_extend {w : List α} (hw : turn r w = w) (n : ℕ) :
    turn r (extend w n) = extend w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [extend,turn_append,ih,hw]
    have hm := extend_add w n 1
    simpa only [extend,List.append_nil] using hm.symm

variable {r} {A : List α → ℝ} (h : Board r A)

include h

theorem Board.twice_turn (w : List α) : turn r (turn r w) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change turn r (turn r ([x] ++ w)) = _
    rw [turn_append,turn_append,ih]
    change r (r x) :: w = _
    rw [h.twice x]

theorem Board.strip {w : List α} (hw : turn r w = w) : Strip (paired A w) := by
  refine ⟨h.empty,fun n => ?_,?_⟩
  · have hp := h.reflect (extend w n) (extend w (n+2))
    rw [turn_extend r hw,turn_extend r hw,← extend_add,← extend_add,← extend_add] at hp
    rw [show n+(n+2) = 2*(n+1) by omega,show n+n = 2*n by omega,
      show n+2+(n+2) = 2*(n+2) by omega] at hp
    exact hp
  obtain ⟨C,hC⟩ := h.ends w
  have ht (n : ℕ) : A (extend w n) ≤ n*C := by
    induction n with
    | zero => simp [extend,h.empty]
    | succ n ih =>
      rw [extend,Nat.cast_succ,add_mul,one_mul]
      linarith only [ih,(hC (extend w n)).2]
  refine ⟨2*C,fun n => ?_⟩
  refine (ht (2*n)).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Chess
end
