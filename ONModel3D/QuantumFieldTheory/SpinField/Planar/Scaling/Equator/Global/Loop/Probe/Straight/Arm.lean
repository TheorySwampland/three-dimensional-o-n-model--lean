module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Radial.Estimate
public import UniqueCFT.Entropy.Inner.Measurable
public import UniqueCFT.Entropy.Inner.Saturation.Dyadic

/-! Fixed angular cuts and finite arm lengths on logarithmic scales.
The discarded part is itself a positive arm, so its secant is decreasing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Entropy.Sweep.Inner.Saturation (armSecant)
open Window.Pulse
open Potential.Radial (armDifference shortfall)
open Front (core mask mask_valid core_mask)

variable {S : Finset Sweep.Site → ℝ} {M a u v : ℝ}

def arm (S : Finset Sweep.Site → ℝ) (v t : ℝ) := Tube.arm S v t / v

def front (S : Finset Sweep.Site → ℝ) (a t : ℝ) :=
  relativeContact S (exp t) (angleMask (mask a) (exp t))

def back (S : Finset Sweep.Site → ℝ) (a t : ℝ) :=
  relativeContact S (exp t) (fun z => 1 - angleMask (mask a) (exp t) z)

def slope (S : Finset Sweep.Site → ℝ) (a t : ℝ) :=
  fullMean S (exp t) (mask a)

def loss (S : Finset Sweep.Site → ℝ) (a v t : ℝ) := armSecant (back S a t) v

theorem front_law (hs : StripEntropy S M) (ha : 0 ≤ a) (t : ℝ) :
    ArmLaw (front S a t) (exp t * contactRate S (exp t)) :=
  relative_armLaw hs (exp_pos _) (mask_valid ha) (angleMask_add _ _)

theorem back_law (hs : StripEntropy S M) (ha : 0 ≤ a) (t : ℝ) :
    ArmLaw (back S a t) (exp t * contactRate S (exp t)) :=
  relative_armLaw hs (exp_pos _) (mask_valid ha).complement
    (fun _ _ => by rw [angleMask_add])

theorem slope_eq (hs : StripEntropy S M) (ha : 0 ≤ a) (t : ℝ) :
    slope S a t = armSlope (front S a t) :=
  (armSlope_angle hs (exp_pos _) (mask_valid ha)).symm

theorem split (hs : StripEntropy S M) (ha : 0 ≤ a) (hv : 0 ≤ v) (t : ℝ) :
    armSecant (front S a t) v + loss S a v t = arm S v t := by
  rw [loss,armSecant,armSecant,← add_div,front,back,arm,Tube.arm,mul_comm (exp t)]
  rw [armLimit_split hs (exp_pos _) (mask_valid ha) (angleMask_add _ _) hv]

theorem loss_nonneg (hs : StripEntropy S M) (ha : 0 ≤ a) (hv : 0 ≤ v) (t : ℝ) :
    0 ≤ loss S a v t := div_nonneg ((back_law hs ha t).limit_nonneg hv) hv

theorem loss_anti (hs : StripEntropy S M) (ha : 0 ≤ a) (hu : 0 < u) (huv : u ≤ v)
    (t : ℝ) : loss S a v t ≤ loss S a u t :=
  ratio_antitone (back_law hs ha t).limit_concave (back_law hs ha t).limit_zero.ge
    hu (hu.trans_le huv) huv

theorem arm_anti (hs : StripEntropy S M) (hu : 0 < u) (huv : u ≤ v)
    (t : ℝ) : arm S v t ≤ arm S u t :=
  ratio_antitone (Tube.arm_concave hs t) (by simp [Tube.arm]) hu (hu.trans_le huv) huv

theorem secant_le (hs : StripEntropy S M) (ha : 0 ≤ a) (hv : 0 < v) (t : ℝ) :
    arm S v t ≤ slope S a t + loss S a v t := by
  rw [← split hs ha hv.le,slope_eq hs ha]
  exact add_le_add ((front_law hs ha t).ratio_le_slope hv) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight
end
