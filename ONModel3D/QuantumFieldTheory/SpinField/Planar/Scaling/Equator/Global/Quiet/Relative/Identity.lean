module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Join.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Change.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Remove the disk terms before estimating either shoulder.
The signed reference contributes one interval integral and a
cosine projection at the inner radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative

open Real Set MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop Loop.Time

def error (S : Finset Sweep.Site → ℝ) (b a R r : ℝ) :=
  Probe.impulse S R r - Probe.central S R r 0 + shoulders S b a R r -
    Change.transfer S b R r

def correction (Z : ℝ → ℝ) (a R r : ℝ) :=
  π * (∫ t in log r..log (R+2*r), Z t) - 2*π*((R+r)/r)*cos a*Z (log r)

variable {S : Finset Sweep.Site → ℝ} {M R r : ℝ}

private theorem baseline (hs : StripEntropy S M) (hr : 0 < r) (hR : r ≤ R) :
    Probe.impulse S R r - Probe.central S R r 0 = Fixed.Recover.baseline S R r := by
  have h := junction hs (show ArcLoop.Gap (R+r) r from ⟨hr,by linarith only [hr,hR]⟩)
    (show (0:ℝ) ∈ Icc 0 (π/2) from ⟨le_rfl,(half_pos pi_pos).le⟩)
  have he : rimMean S R r 0 = 0 := by simp [rimMean,Probe.long,Probe.rim]
  rw [he,sub_zero] at h
  exact (eq_sub_iff_add_eq.mpr h.symm)

theorem identity (hs : StripEntropy S M) (hr : 0 < r) (hR : r ≤ R)
    {Z : ℝ → ℝ} (hz : ∀ a b, IntervalIntegrable Z volume a b) (b a : ℝ) :
    error S b a R r - correction Z a R r =
      2*π*((R+r)/r) *
        ((Fixed.inner S r R b a - Fixed.single S r b a - r*Shoulder.force S r R b) +
         (Fixed.outer S r (R+2*r) b a + Fixed.single S r b a -
           (straightLog S (log r) - pairLog S (log r) - cos a*Z (log r)) +
           r/(2*(R+2*r-r)) *
             (∫ t in log r..log (R+2*r), straightLog S t - pairLog S t - Z t))) := by
  have hg : IntervalIntegrable (fun t => straightLog S t - pairLog S t)
      volume (log r) (log (R+2*r)) :=
    ((Probe.Straight.ceiling_continuous hs).sub
      (Probe.Straight.reading_continuous hs)).intervalIntegrable _ _
  have hc : 2*π*((R+r)/r) * (r/(2*(R+2*r-r))) = π := by
    rw [show R+2*r-r = R+r by ring]
    field_simp [(add_pos (hr.trans_le hR) hr).ne',hr.ne']
  rw [error,baseline hs hr hR,Change.transfer,Fixed.Join.disk hs hr (hr.trans_le hR),
    correction,intervalIntegral.integral_sub hg (hz _ _)]
  linear_combination (∫ t in log r..log (R+2*r), Z t) * hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative
end
