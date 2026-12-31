module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Push

/-! The signed action on graph measures is the dual of a bounded action on Borel tables. It acts on each physical atom without changing its price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit

open Recovery.Letter.Restart.Symmetry (Signed)
open Letter.Period.Magnetic (N)
open Slot (Local Mass point)

variable {κ : Type} {F : Frame κ} {u : ℝ} (g h : Signed (Fin 2))

def push : Mass F u →L[ℝ] Mass F u :=
  N.push (turn g) (polarity g ∘ Subtype.val) (measurable_turn g)
    ((measurable_polarity g).comp measurable_subtypeVal) zero_le_one
    (fun _ => (abs_polarity g _).le)

def pull : Table.Map (Local F u) →L[ℝ] Table.Map (Local F u) :=
  N.pull (turn g) (polarity g ∘ Subtype.val) (measurable_turn g)
    ((measurable_polarity g).comp measurable_subtypeVal) zero_le_one
    (fun _ => (abs_polarity g _).le)

theorem push_norm : ‖push (F := F) (u := u) g‖ ≤ 1 := N.norm_push_le _ _ _ _ _ _

theorem pull_at (f : Table.Map (Local F u)) (w : Local F u) :
    pull g f w = polarity g w.val * f (turn g w) := rfl

theorem eval_push (μ : Mass F u) (f : Table.Map (Local F u)) :
    N.eval _ (push g μ) f = N.eval _ μ (pull g f) := rfl

theorem push_mul (μ : Mass F u) : push g (push h μ) = push (g*h) μ := by
  apply N.ext
  intro f
  rw [eval_push,eval_push,eval_push]
  refine congrArg (N.eval _ μ) (Table.ext fun w => ?_)
  rw [pull_at,pull_at,pull_at,turn_mul,polarity_mul,mul_assoc]
  rfl

theorem push_point (η : Wide) (w : Local F u) :
    push g (point η w) = polarity g w.val • point η (turn g w) := by
  rw [point,map_smul,push,N.push_dirac,point,price_turn,smul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit
end
