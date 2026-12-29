module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Integrate.Work
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The area swept between the two radii computes the uniform split
mean of the convex force. Its remainder is exactly the time integral
of the measured slope at this same opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide

open MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open Potential.Slide (mean splitForce)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {L r X : ℝ}

private theorem mean_eq (F : ℝ → ℝ → ℝ) (hL : 0 < L) :
    mean F L = (∫ t in (0:ℝ)..L, F (L-t) t)/L := by
  let g (t : ℝ) := F (L-t) t
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun t => g (L*t)) 1
  rw [sub_self,sub_zero,intervalIntegral.integral_comp_mul_left g hL.ne',mul_zero,
    mul_one,smul_eq_mul] at he
  rw [mean,div_eq_inv_mul,← he]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [g,splitForce]
  rw [show L-L*(1-t)=L*t by ring]

theorem secant (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hx : r ≤ X)
    (hL : L ∈ Ioc (0:ℝ) (1/4)) :
    (X-r) * mean (Same.force (entropy ν) r X) L =
      (∫ t in log r..log X, straightLog (entropy ν) t - pairLog (entropy ν) t -
        freeSlope (entropy ν) L t)/2 := by
  obtain ⟨_,_,hc,_,hw⟩ := Prior.rectangle
  have hs := Plane.strip hν
  have hf := Plane.reflection hν
  have he := Probe.Straight.Side.exterior hν
  have hi := Radial.unit_force (Plane.box hν) hs hf he hc hw
  obtain ⟨_,hk,hh⟩ := Radial.half_bound (Plane.box hν) hs he hc hw
  have h₁ := slide_integral hs hf hi he hk hh hr hx hL
  let g (s : ℝ) := ∫ v in (0:ℝ)..L, Radial.cut (entropy ν) s L v
  have h₂ := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := log r) (b := log X) (g := g) continuous_exp.continuousOn
    (fun t _ => hasDerivAt_exp t) (fun t _ => (exp_pos t).le)
  rw [exp_log hr,exp_log (hr.trans_le hx)] at h₂
  rw [mean_eq _ hL.1,← mul_div_assoc,h₁]
  change (∫ s in r..X, g s)/L = _
  rw [← h₂,← intervalIntegral.integral_div,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [g,Function.comp_apply]
  rw [Radial.slope_eq hs hf hi ⟨hL.1,by linarith only [hL.2]⟩,Radial.read]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide
end
