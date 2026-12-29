module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side.Sector.Window

/-! Preserve the relative factors of the two sector charges under
the same exponential time average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion
open Probe.Straight.Side.Sector (farLog)

variable {S : Finset Sweep.Site → ℝ} {M α β t : ℝ}

private theorem scale_smooth {Y Z : ℝ → ℝ} {c : ℝ} (he : ∀ s, Z s = c * Y s) (α t : ℝ) :
    smooth α Z t = c * smooth α Y t := by
  rw [smooth,smooth,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  exact (congrArg (timeKernel α v * ·) (he (t+v))).trans (mul_left_comm ..)

theorem far_smooth (S : Finset Sweep.Site → ℝ) (hb : 2*β ∈ Ioc (0:ℝ) (1/1000000)) (α t : ℝ) :
    smooth α (farLog S (1/128) (2*β)) t = 2 * smooth α (signal S (far β)) t :=
  scale_smooth (far_eq S hb) α t

theorem near_smooth (S : Finset Sweep.Site → ℝ) (hb : 2*β ∈ Ioc (0:ℝ) (1/1000000)) (α t : ℝ) :
    smooth α (smallCharge S (2*β)) t = (1/2:ℝ) * smooth α (signal S (near β)) t :=
  scale_smooth (near_eq S hb) α t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side
end
