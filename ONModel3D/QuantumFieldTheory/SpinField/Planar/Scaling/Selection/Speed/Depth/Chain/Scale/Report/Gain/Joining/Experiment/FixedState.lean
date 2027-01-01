module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Recursion

/-! Transfer covariance of each weighted impulse to the entire state used by the radial query. -/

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

theorem fixed_state (hc : Flow.Control T f g D L) (hρ : 0 ≤ ρ) (hL : ρ ≤ L)
    (hu : IsUnit (1-Line.move 1 (ρ • T))) (w : Line V)
    {G : H →L[ℝ] H} (hG : ∀ y, G (T y) = T (G y))
    (hb : ∀ n : ℤ, let x := f (D (base T f g D ρ w n))
      G x = x) (j : ℤ) :
    G (state (ρ • T) f g D w j) = state (ρ • T) f g D w j := by
  have he (y : H) : G ((ρ • T) y) = (ρ • T) (G y) := by
    rw [_root_.smul_apply,_root_.smul_apply,map_smul,hG]
  refine invariant_recursion (x := state (ρ • T) f g D w)
    (b := fun n => (ρ • T) (f (D (base T f g D ρ w n)))) hu he
    (state_step hc hρ hL w) ?_ j
  intro n
  exact (he _).trans (congrArg (ρ • T) (hb n))

omit [CompleteSpace H] in
theorem fixed_dual (hc : Flow.Control T f g D L)
    {G : H →L[ℝ] H} {R : V →L[ℝ] V}
    (hf : ∀ y, f (R y) = G (f y)) (hg : ∀ y, g (G y) = R (g y))
    {x : V} (hx : R x = x) :
    G (f (D x)) = f (D x) := by
  have hh (y : V) : D (g (f y)) = y :=
    congrArg (fun A : V →L[ℝ] V => A y) hc.dual
  have he : g (f (D x)) = x := congrArg (fun A : V →L[ℝ] V => A x) hc.dual'
  rw [← hf]
  refine congrArg f ?_
  exact (hh (R (D x))).symm.trans (by rw [hf,hg,he,hx])

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
