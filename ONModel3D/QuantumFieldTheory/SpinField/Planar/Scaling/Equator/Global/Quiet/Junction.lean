module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Rim
public import UniqueCFT.Entropy.Loop.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Exact separation of the disk terms from the long circular
measurement, retaining the two ends with their original signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open MeasureTheory Set Real
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Loop.Probe

def rimMean (S : Finset Sweep.Site → ℝ) (R r a : ℝ) :=
  r^2 * long (rim S (R+r) r a) / angleWidth

variable {S : Finset Sweep.Site → ℝ} {M R r a : ℝ}

theorem junction (hs : StripEntropy S M) (h : Gap (R+r) r) (ha : a ∈ Icc 0 (π/2)) :
    diskRemainder S R + diskRemainder S (R+2*r) =
      impulse S R r - central S R r a + 2*π*((R+r)/r)*
        (straightLog S (log r) - pairLog S (log r) - rimMean S R r a) := by
  have hr := h.pos
  have h₁ : 0 ≤ 3*angleWidth := by linarith only [angleWidth_pos]
  have h₂ : 4*angleWidth ≤ π/2 := by unfold angleWidth; linarith only
  have h₃ : 3*angleWidth ≤ 4*angleWidth := by linarith only [angleWidth_pos]
  have hf := band_integrable h hs (le_refl 0) (le_refl π) pi_pos.le h₁ h₂ h₃
  have hc := band_integrable h hs ha.1 (sub_le_self _ ha.1)
    (by linarith only [ha.2]) h₁ h₂ h₃
  have hp := primitive h hs h₁ h₂ h₃
  have he (x : ℝ) :
      2*π*((R+r)/r)*(straightLog S (log r) - pairLog S (log r) - r^2*x/angleWidth) =
      4*π*(R+r)*r*rootMean S r - 2*π*(R+r)*stripCeiling S - 16*((R+r)*r)*x := by
    rw [straightLog,pairLog,exp_log hr,contactRate,stripGap,angleWidth]
    have hπ := pi_pos
    field_simp
    ring
  rw [rimMean,he,impulse,central,diskRemainder,diskRemainder]
  unfold long rim
  rw [intervalIntegral.integral_sub hf hc]
  rw [show 4*angleWidth-3*angleWidth = π/8 by unfold angleWidth; ring] at hp
  linarith only [hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
end
