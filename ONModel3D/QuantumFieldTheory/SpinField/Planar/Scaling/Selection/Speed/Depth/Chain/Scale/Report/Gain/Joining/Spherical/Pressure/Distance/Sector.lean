module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Restriction
import Mathlib.Tactic.Linarith

/-! Ordinary sector stability follows from the real second derivative bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Tuning

variable {V W E F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : V → V →L[ℝ] W} {A L : E →L[ℝ] F} {u K H : ℝ} {x : V}

namespace Restriction

variable (a : Restriction D x A L u)

theorem ordinary {f : V → W} {R : ℝ}
    (hi : ∀ y, ‖a.i y‖ ≤ ‖y‖) (hj : ∀ w, ‖w‖ ≤ ‖a.j w‖)
    (hd : Regular f D R H) (hx : ‖x‖ ≤ R)
    (hk : ‖u‖ * H ≤ K) : ‖L-A‖ ≤ K * ‖x‖ := by
  have hn : 0 ≤ K := (mul_nonneg (norm_nonneg _) hd.nonneg).trans hk
  have hu : ‖D x-D 0‖ ≤ H * ‖x‖ := by
    simpa only [sub_zero] using hd.derivative (Y := x) (Z := 0)
      (by linarith [hd.radius]) (by rw [norm_zero]; linarith [hd.radius])
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hn (norm_nonneg _)) ?_
  exact a.measured (.refl ℝ E) (.refl ℝ F) (.refl ℝ V) (.refl ℝ W) hi hj
    (fun v => (D x-D 0).le_of_opNorm_le hu v) hd.nonneg hk

end Restriction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
