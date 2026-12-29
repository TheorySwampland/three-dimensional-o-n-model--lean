module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The upper isolated tip preserves the entire straight contribution.
The factor cos a falls only on the centered force. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Solo (signal q)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p x : ℝ}


open Radial (equalForce cut)
open UniqueCFT.Entropy.Sweep.Shoulder

variable {S : Finset Sweep.Site → ℝ} {M a t : ℝ}

theorem single_mid (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hi : Fillet.UnitForce S (1/2)) (ha : a ∈ Ioc (0:ℝ) (1/4)) (t : ℝ) :
    single S (exp t) (2*a) a - (straightLog S t - pairLog S t)/2 =
      cos a * (exp t * equalForce S t a a - (straightLog S t - pairLog S t)/2) := by
  have hL : 2*a ∈ Ioc (0:ℝ) (1/2) :=
    ⟨mul_pos zero_lt_two ha.1,by linarith only [ha.2]⟩
  have he := Radial.Arc.project hf hi (exp_pos t) hL
  rw [← intervalIntegral.integral_of_le hL.1.le] at he
  have hp := Radial.Arc.integrable hs (exp t) (2*a)
  have hh := half_projection ha.1.le hp (Radial.arc_reflect hf (exp_pos t) hL) he
  have hs' : IntervalIntegrable (fun θ => sin θ * Radial.Arc.p S (exp t) (2*a) θ)
      volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1.le).mpr
      ((hp.mono_set (Icc_subset_Icc_right (by linarith only [ha.1]))).continuousOn_mul
        continuous_sin.continuousOn isCompact_Icc)
  change (exp t)^2 * (∫ θ in (0:ℝ)..a,
    sin θ * (rootMean S (exp t) - Radial.Arc.p S (exp t) (2*a) θ)) - _ = _
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (continuous_sin.intervalIntegrable _ _ |>.mul_const _) hs',
    intervalIntegral.integral_mul_const,integral_sin,cos_zero,equalForce,cut,← two_mul a]
  unfold straightLog pairLog contactRate stripGap
  linear_combination -(exp t) * hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
