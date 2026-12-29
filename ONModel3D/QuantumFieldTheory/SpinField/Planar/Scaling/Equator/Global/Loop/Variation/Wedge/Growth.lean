module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Envelope
import UniqueCFT.Entropy.Loop.TorqueDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integrate the half-disk majorant against the explicit primitive.
Multiplying by the initial radius leaves only logarithmic growth,
uniformly over all smaller radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open Filter Set MeasureTheory Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump.Flat

variable {S : Finset Sweep.Site → ℝ} {M K R u : ℝ}

theorem growth (hs : StripEntropy S M) (he : ExteriorDecay S) (hk : 0 ≤ K)
    (hh : Step.HalfBound S K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r > (0:ℝ), budget S r ≤ A * (1 + Real.log (2+r)) := by
  refine ⟨8*K,by positivity,fun r hr => ?_⟩
  refine csSup_le ⟨_,r,⟨hr,le_rfl⟩,rfl⟩ ?_
  rintro _ ⟨x,hx,rfl⟩
  have hp := hx.1
  have ht : Erase.tail S x ≤ 4*K * ((2+log (2+x))/(2+x)) := by
    rw [← Flux.tailBound_integral hp.le,← integral_const_mul]
    refine setIntegral_mono_on
      ((Erase.integrable_B hs he hk hh).mono_set (Ioi_subset_Ioi hp.le))
      ((Flux.tailBound_integrable hp.le).const_mul (4*K)) measurableSet_Ioi ?_
    intro y hy
    have hy' := hp.trans hy
    have hl := log_nonneg (by linarith only [hy'] : 1 ≤ 2+y)
    refine (hh y hy').trans ?_
    rw [Flux.tailBound,← mul_div_assoc,show 4*K*(1+log (2+y)) = K*(1+log (2+y))*4 by ring,
      div_le_div_iff₀ (by positivity) (by positivity),mul_assoc _ 4]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [hy',sq_nonneg y]
  have hl := log_nonneg (by linarith only [hp] : 1 ≤ 2+x)
  have hm := log_le_log (by positivity : 0 < 2+x) (add_le_add_right hx.2 2)
  refine (mul_le_mul_of_nonneg_left ht hp.le).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (show x ≤ 2+x by linarith) (by positivity : 0 ≤ 4*K*((2+log (2+x))/(2+x)))).trans ?_
  rw [mul_left_comm,mul_div_cancel₀ _ (by positivity : 2+x ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_left hm hk,mul_nonneg hk hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
end
