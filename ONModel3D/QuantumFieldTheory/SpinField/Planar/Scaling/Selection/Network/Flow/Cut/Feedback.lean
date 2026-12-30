module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Convolution

/-! An ordinary product split at the first return to a prescribed space. All identities involve finite sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A propagation operator together with the two ends of a correction. -/
structure Feedback (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] where
  S : E →L[ℝ] E
  U : X →L[ℝ] E
  V : E →L[ℝ] X

namespace Feedback

variable (a : Feedback E X)

def full : E →L[ℝ] E := a.S + a.U.comp a.V

def kernel (n : ℕ) : X →L[ℝ] X := a.V.comp ((a.S^n).comp a.U)

def state (w : ℕ → X) := past (fun j => (a.S^j).comp a.U) w

theorem state_zero (w : ℕ → X) : a.state w 0 = 0 := past_zero _ _

theorem state_succ (w : ℕ → X) (n : ℕ) :
    a.state w (n+1) = a.S (a.state w n) + a.U (w n) := by
  rw [state,past_succ,pow_zero,add_comm]
  have h (j : ℕ) : (a.S^(j+1)).comp a.U = a.S.comp ((a.S^j).comp a.U) := by
    rw [pow_succ']
    rfl
  simp only [h,past_comp]
  rfl

theorem kernel_past (w : ℕ → X) (n : ℕ) : past a.kernel w n = a.V (a.state w n) :=
  past_comp _ _ _ _

theorem state_step (w : ℕ → X) (n : ℕ) {y : X} (he : w n = a.V (a.state w n) + y) :
    a.state w (n+1) = a.full (a.state w n) + a.U y := by
  rw [state_succ,he,map_add,← add_assoc]
  rfl

def initial (x : E) (n : ℕ) := a.V ((a.S^n) x)

def signal (x : E) (n : ℕ) := a.V ((a.full^n) x)

theorem power (x : E) (n : ℕ) : (a.full^n) x = (a.S^n) x + a.state (a.signal x) n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,state_zero,add_zero]
  | succ n ih =>
    rw [state_succ,pow_succ',pow_succ']
    change a.S ((a.full^n) x) + a.U (a.signal x n) = a.S ((a.S^n) x) + _
    rw [ih,map_add,add_assoc]

theorem renewal (x : E) (n : ℕ) :
    a.signal x n = a.initial x n + past a.kernel (a.signal x) n := by
  rw [kernel_past,signal,a.power,map_add]
  rfl

def edge (L : E →L[ℝ] ℝ) (j : ℕ) : X →L[ℝ] ℝ := L.comp ((a.S^j).comp a.U)

theorem observation (L : E →L[ℝ] ℝ) (x : E) (n : ℕ) :
    L ((a.full^n) x) = L ((a.S^n) x) + past (a.edge L) (a.signal x) n := by
  rw [a.power,map_add]
  exact congrArg (_ + ·) (past_comp L (fun j => (a.S^j).comp a.U) _ _).symm

end Feedback

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
