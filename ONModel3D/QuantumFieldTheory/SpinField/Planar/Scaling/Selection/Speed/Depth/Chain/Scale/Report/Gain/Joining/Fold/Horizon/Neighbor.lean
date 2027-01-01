module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Probe
import Mathlib.Data.Nat.Find

/-! The lower cutoff of the mesh is inactive at a moving probe, so the next probe is the next chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Horizon

open Filter Asymptotics Real
open Meet (PositiveScale window)
open Meet.Trajectory (Position)
open scoped Classical

namespace Wide

variable {w J a : ℕ → ℝ} {R S : ℕ → ℕ} {g l : Filter ℕ}
    (h : Wide g l w J a R S)
include h

theorem moving_next (i : Position l a) :
    ∀ᶠ s in l, move ((i.next h.active).val s) s = move (i.val s) s + 1 := by
  obtain ⟨H,hH⟩ := locate h.active i
  filter_upwards [hH,h.displacement H] with s hi hs
  have hu : Integrability.cap S s ≤ s := Nat.findGreatest_le _
  have ht := (hs _ hi).1.trans hu
  change move (i.val s + 1) s = _
  unfold move
  omega

theorem next_position (i : Position l a) :
    Tendsto (fun s => move (i.val s) s + 1) l g :=
  (h.position (i.next h.active)).congr' (h.moving_next i)

theorem next_time (i : Position l a) :
    window a =o[l] fun s => (R (move (i.val s) s + 1):ℝ) :=
  (h.moving_time (i.next h.active)).congr' EventuallyEq.rfl
    ((h.moving_next i).mono fun _ he => congrArg (fun n => (R n:ℝ)) he)

end Wide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Horizon
end
