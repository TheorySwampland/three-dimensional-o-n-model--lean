module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Income
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Fit the two shoulder weights under the same truncated angular
weight that occurs in the reading at this aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory Set Real StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open NonGaussian (betaChi)
open Plane (entropy)
open Window (aperture)
open Solo (signal cap q near far error)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z γ x θ ε : ℝ} {t : ℕ → ℝ}

namespace ShoulderFee

theorem remote (hp : p ∈ Ioc (0:ℝ) (1/384)) (he : 0 < ε) (ht : 0 < θ) :
    far ε θ ≤ 4096 * cap p ε θ := by
  rw [cap,far]
  split
  · rename_i h
    have hh : (1/64:ℝ) ≤ θ/ε := (le_div_iff₀ he).mpr (by rw [mul_comm,← mul_div_assoc,mul_one]; exact h)
    have hl : 1/64 ≤ q p ε θ := by
      refine le_min ?_ (by norm_num)
      refine le_trans ?_ (rpow_le_rpow (by norm_num) hh hp.1.le)
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge
        (by norm_num : (0:ℝ)<1/64) (by norm_num) (show p ≤ 1 by linarith only [hp.2])
    have hu : ε/θ ≤ 64 := (div_le_iff₀ ht).mpr (by linarith only [h])
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4096)]
    exact le_min (by linarith only [hl,hu])
      (le_mul_of_one_le_left (div_nonneg he.le ht.le) (by norm_num))
  unfold q
  positivity

theorem close (hp : p ∈ Ioc (0:ℝ) (1/384)) (he : ε ∈ Ioc (0:ℝ) 1) (ht : 0 < θ) :
    near ε θ ≤ cap p ε θ := by
  have hh := he.1
  rw [cap,q,near]
  split
  · rename_i h
    have hθ : θ ≤ ε := h.trans (half_le_self hh.le)
    have hv := hθ.trans he.2
    have hz : θ ≤ θ/ε := (le_div_iff₀ hh).mpr (mul_le_of_le_one_right ht.le he.2)
    have hl := rpow_le_rpow_of_exponent_ge ht hv
      (show p ≤ (1/12:ℝ) by linarith only [hp.2])
    have hu := rpow_le_one ht.le hv (show (0:ℝ) ≤ 1/12 by norm_num)
    exact le_min (le_min (hl.trans (rpow_le_rpow ht.le hz hp.1.le)) hu)
      (hu.trans ((one_le_div ht).mpr hθ))
  positivity

end ShoulderFee

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
end
