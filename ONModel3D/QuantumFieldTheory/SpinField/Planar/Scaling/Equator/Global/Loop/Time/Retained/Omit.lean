module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Arc.Profile
public import UniqueCFT.Entropy.Inner.Test

/-! The soft angular discard is an arm in its own right.
Integrate the profile comparison all the way from zero to the measured length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Inner
open Inner.Saturation (armSecant)
open Probe.Straight
open Probe.Straight.Leakage (tip tip_test)

variable {S : Finset Sweep.Site → ℝ} {M ε d v : ℝ}

variable {m : ℝ → ℝ}

def omitted (S : Finset Sweep.Site → ℝ) (m : ℝ → ℝ) (v t : ℝ) : ℝ :=
  armSecant (relativeContact S (exp t) (angleMask (fun θ => 1 - m θ) (exp t))) v

theorem omitted_measurable (hs : StripEntropy S M) (hm : AngleTest m) (hv : 0 < v) :
    Measurable (omitted S m v) := by
  have h := secant_measurable hs hm.complement.mask (fun _ => angleMask_add _ _) hv
  exact h

theorem omitted_nonneg (hs : StripEntropy S M) (hm : AngleTest m) (hv : 0 < v) (t : ℝ) :
    0 ≤ omitted S m v t :=
  div_nonneg ((relative_armLaw hs (exp_pos t) hm.complement.mask
    (angleMask_add _ _)).limit_nonneg hv.le) hv.le

private theorem residual_integrable (hs : StripEntropy S M) (hf : FlipInvariant S)
    (hm : AngleTest m) (v t : ℝ) :
    IntegrableOn (profileRemainder S (exp t) m) (Ico 0 v) := by
  have h : ContinuousOn (profileRemainder S (exp t) m) (Icc 0 v) := fun _ hu =>
    (profileRemainder_continuousAt hs hf (exp_pos t) hm.mask hu.1).continuousWithinAt
  exact (h.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self

private theorem residual_bound (hs : StripEntropy S M) (hf : FlipInvariant S)
    (hm : AngleTest m) (he : 0 < ε) (hc : ∀ θ > 0, 1-m θ ≤ ε/θ)
    (hv : 0 < v) (hd : 0 < d) (t : ℝ) :
    armLimit (relativeContact S (exp t) (angleMask (fun θ => 1 - m θ) (exp t))) v ≤
      armLimit (back S d t) v + ε/d * armLimit (relativeContact S (exp t) (fun _ => 1)) v := by
  have hm' : ∀ θ ∈ Ioo (0:ℝ) (π/2), 1 - m θ ≤ tip d θ + ε/d * (1:ℝ) := by
    intro θ hθ
    rw [mul_one,tip,Probe.Front.mask]
    by_cases h : θ ∈ Ioi d
    · rw [indicator_of_mem h,sub_self,zero_add]
      exact (hc θ hθ.1).trans (div_le_div_of_nonneg_left he.le hd (le_of_lt h))
    rw [indicator_of_notMem h,sub_zero]
    exact (sub_le_self _ (hm.bounds θ hθ.1.le).1).trans (le_add_of_nonneg_right
      (div_nonneg he.le hd.le))
  have hi := residual_integrable hs hf (tip_test d) v t
  have hj := (residual_integrable hs hf unitTest v t).const_mul (ε/d)
  rw [armLimit_profile hs hf (exp_pos t) hm.complement.mask hv.le,
    show armLimit (back S d t) v = ∫ u in Ico 0 v, profileRemainder S (exp t) (tip d) u from
      armLimit_profile hs hf (exp_pos t) (tip_test d).mask hv.le,
    ← angleMask_one (exp t),armLimit_profile hs hf (exp_pos t) unitTest.mask hv.le,
    ← integral_const_mul,← integral_add hi hj]
  exact setIntegral_mono_on (residual_integrable hs hf hm.complement v t) (hi.add hj)
    measurableSet_Ico (fun _ hu => profileRemainder_le hs (exp_pos t)
      hm.complement (tip_test d) unitTest hm' hu.1)

theorem omitted_le (hs : StripEntropy S M) (hf : FlipInvariant S) (hm : AngleTest m)
    (he : 0 < ε) (hc : ∀ θ > 0, 1-m θ ≤ ε/θ) (hv : 0 < v) (hd : 0 < d) (t : ℝ) :
    omitted S m v t ≤ Probe.Straight.loss S d v t + ε/d * Probe.Straight.arm S v t := by
  have h := residual_bound hs hf hm he hc hv hd t
  rw [armLimit_one hs (exp_pos t) hv.le] at h
  rw [omitted,armSecant,Probe.Straight.loss,armSecant,Probe.Straight.arm,
    Window.Pulse.Tube.arm,mul_comm (exp t),← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right h hv.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained
end
