module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Recover.Read
public import UniqueCFT.Entropy.Loop.Time
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The larger disk contributes exactly the integrated straight–pair
difference. This term and the mixed force identify the two-shoulder
reading with the sector endpoint and the two tip errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Join

open MeasureTheory Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M r R X : ℝ}

theorem disk_sub (hs : StripEntropy S M) (hr : 0 < r) (hX : 0 < X) :
    diskRemainder S X - diskRemainder S r =
      π * ∫ t in log r..log X, straightLog S t - pairLog S t := by
  have h := (hs.disk_regular (log r) (log X)).integral_deriv_eq_sub
  simp_rw [hs.disk_derivative,intervalIntegral.integral_const_mul] at h
  simpa only [diskLog,exp_log hr,exp_log hX] using h.symm

theorem disk (hs : StripEntropy S M) (hr : 0 < r) (hR : 0 < R) (b a : ℝ) :
    Recover.baseline S R r + Quiet.shoulders S b a R r -
        2 * Radial.endpoint S b (log r) (log R) =
      2*π*((R+r)/r) *
        ((inner S r R b a - single S r b a - r*Shoulder.force S r R b) +
          (outer S r (R+2*r) b a + single S r b a -
            (straightLog S (log r) - pairLog S (log r)) +
            r/(2*(R+2*r-r)) * (∫ t in log r..log (R+2*r), straightLog S t - pairLog S t))) := by
  have hX : 0 < R+2*r := add_pos hR (mul_pos two_pos hr)
  have hd := disk_sub hs hr hX
  have hc : 2*π*((R+r)/r) * (r/(2*(R+2*r-r))) = π := by
    rw [show R+2*r-r = R+r by ring]
    field_simp [(add_pos hR hr).ne',hr.ne']
  have hm : 2*π*((R+r)/r) * r = 2*π*(r+R) := by
    rw [mul_assoc,div_mul_cancel₀ _ hr.ne',add_comm R r]
  simp only [Recover.baseline,Quiet.shoulders,Radial.endpoint,loopProfile,diskLog,exp_log hr,
    exp_log hR]
  linear_combination hd - (∫ t in log r..log (R+2*r), straightLog S t - pairLog S t) * hc +
    Shoulder.force S r R b * hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Join
end
