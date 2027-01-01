module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.FixedState

/-! An equivariant system carries the whole two-sided response from one localized input to its rotated input. Invertibility fixes the solution uniquely. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Selection.Network Selection.Network.Flow
open Selection.Network.Flow.Slot (Line)
open Calibration.High (base state state_step)
open scoped Ring

namespace Price

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : H →L[ℝ] H} {f : V →L[ℝ] H} {g : H →L[ℝ] V} {D : V →L[ℝ] V}
    {ρ L : ℝ}

theorem state_map (hc : Flow.Control T f g D L) (hρ : 0 ≤ ρ) (hL : ρ ≤ L)
    (hu : IsUnit (1-Line.move 1 (ρ • T))) (w w' : Line V)
    {G : H →L[ℝ] H} (hG : ∀ y, G (T y) = T (G y))
    (hb : ∀ n : ℤ, G (f (D (base T f g D ρ w n))) = f (D (base T f g D ρ w' n)))
    (j : ℤ) :
    G (state (ρ • T) f g D w j) = state (ρ • T) f g D w' j := by
  let A := 1-Line.move 1 (ρ • T)
  let X := state (ρ • T) f g D
  have he (y : H) : G ((ρ • T) y) = (ρ • T) (G y) := by
    rw [_root_.smul_apply,_root_.smul_apply,map_smul,hG]
  have hh (v : Line V) (n : ℤ) : X v n - (ρ • T) (X v (n-1)) =
      (ρ • T) (f (D (base T f g D ρ v (n-1)))) := by
    rw [show X v n = _ from state_step hc hρ hL v n,add_sub_cancel_left]
    rfl
  have hy : A (Line.move 0 G (X w)) = A (X w') := by
    refine BoundedContinuousFunction.ext fun n => ?_
    change G (X w (n-0)) - (ρ • T) (G (X w (n-1-0))) =
      X w' n - (ρ • T) (X w' (n-1))
    rw [sub_zero,sub_zero,← he,← map_sub,hh,hh,he,hb]
  have hinv (y : Line H) : A⁻¹ʳ (A y) = y :=
    congrArg (fun L : Line H →L[ℝ] Line H => L y) (Ring.inverse_mul_cancel A hu)
  have hx := (hinv (Line.move 0 G (X w))).symm.trans
    ((congrArg (fun y => A⁻¹ʳ y) hy).trans (hinv (X w')))
  simpa only [Line.move_apply,sub_zero] using congrArg (fun z : Line H => z j) hx

omit [CompleteSpace H] in
theorem dual_map (hc : Flow.Control T f g D L)
    {G : H →L[ℝ] H} {R : V →L[ℝ] V}
    (hf : ∀ y, f (R y) = G (f y)) (hg : ∀ y, g (G y) = R (g y)) (x : V) :
    G (f (D x)) = f (D (R x)) := by
  have hh (y : V) : D (g (f y)) = y :=
    congrArg (fun A : V →L[ℝ] V => A y) hc.dual
  have he : g (f (D x)) = x := congrArg (fun A : V →L[ℝ] V => A x) hc.dual'
  rw [← hf]
  refine congrArg f ?_
  exact (hh (R (D x))).symm.trans (by rw [hf,hg,he])

end Price

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
