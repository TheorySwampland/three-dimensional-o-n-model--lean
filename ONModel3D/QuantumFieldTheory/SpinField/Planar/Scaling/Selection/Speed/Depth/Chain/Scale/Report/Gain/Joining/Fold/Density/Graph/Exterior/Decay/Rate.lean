module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Stride
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convert the annular gain into exponential decay in the shell index and the inverse cube into its physical density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay

open Critical Filter Finset MeasureTheory Real PowerSeries Network
open WordJet (Direction testNorm)
open Network.Flow (Frame Tuning)
open QFTInfra.Foundation (Point radius)
open Lag.Puncture.Tile (address)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Lag.Endcap
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {i : Fin F.ends.count}
    {m j n k : ℕ} {g a : Spacing} {c : Site} {z : Point 2}

open Lag.Endcap.Gap (exponent exponent_pos)

def rate (F : Frame κ) (k : ℕ) : ℝ := log F.ratio.val * exponent k

theorem rate_pos (hf : Flow.Fit F) (k : ℕ) : 0 < rate F k :=
  mul_pos (log_pos (lt_of_lt_of_le (by norm_num) (ratio hf))) (exponent_pos k)

variable (h : Band F N a g n c)
include h

theorem Band.gate (hf : Flow.Fit F) (hs : 1 ≤ scale a g) :
    16*(diameter a g:ℝ) ≤ ‖c‖ := by
  linarith only [h.lower,starts hf N a g n,(diameter_bound hs).2,hs]

theorem Band.start (hf : Flow.Fit F) : scale a g ≤ ‖c‖ := by
  linarith only [h.lower,starts hf N a g n,scale_pos a g]

theorem Band.positive : 0 < ‖c‖ := by
  linarith only [h.lower,div_pos (wall_pos F N g n) a.property]

theorem Band.price (hf : Flow.Fit F) (hs : 1 ≤ scale a g) (k : ℕ) :
    ((diameter a g:ℝ)/‖c‖)^exponent k ≤ exp (-rate F k*n) := by
  have hp : 0 < F.ratio.val^n := pow_pos F.ratio.property _
  have hu := (beyond F N a g n).trans h.lower
  rw [pow_succ,← mul_assoc] at hu
  have hv : (diameter a g:ℝ) / ‖c‖ ≤ (F.ratio.val^n)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ h.positive hp,one_mul]
    have h₀ := mul_le_mul_of_nonneg_right (ratio hf) (mul_pos (scale_pos a g) hp).le
    linarith only [h₀,hu,mul_le_mul_of_nonneg_right (diameter_bound hs).2 hp.le,
      mul_pos (scale_pos a g) hp]
  refine (Real.rpow_le_rpow (by positivity) hv (exponent_pos k).le).trans_eq ?_
  rw [Real.rpow_def_of_pos (inv_pos.mpr hp),log_inv,log_pow,rate]
  congr 1
  ring

theorem Band.cell : (a.val^3)⁻¹ * (‖c‖^3)⁻¹ ≤ 64 / wall F N g n^3 := by
  have hg : wall F N g n ≤ 4*(a.val*‖c‖) := by
    linarith only [(div_le_iff₀ a.property).mp h.lower]
  have hc := h.positive
  have ha := a.property
  have hw := wall_pos F N g n
  rw [← mul_inv,← one_div,div_le_div_iff₀ (mul_pos (pow_pos ha 3) (pow_pos hc 3)) (pow_pos hw 3)]
  linarith only [pow_le_pow_left₀ hw.le hg 3]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay
end
