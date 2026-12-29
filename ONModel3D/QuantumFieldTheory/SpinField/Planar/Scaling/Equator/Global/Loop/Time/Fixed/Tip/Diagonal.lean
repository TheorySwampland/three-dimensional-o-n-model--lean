module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Force
import Mathlib.Tactic.Linarith

/-! Subtract the straight contribution before using the split-angle
comparison. Two interior slopes control the equal-radius force. -/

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


open UniqueCFT.Selection.WingMotion (freeSlope)
open Radial (equalForce)

theorem slope_band (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) {a b : ℝ} (ha : 0 < a) (hb : b ∈ Icc a (exp x)) (t : ℝ) :
    |freeSlope (entropy ν) b t| ≤ 8*(a/exp x)^(-p)*budget (entropy ν) p x t := by
  refine (slope_bound hν hp hx ⟨ha.trans_le hb.1,hb.2⟩ t).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (div_pos ha (exp_pos _))
      (div_le_div_of_nonneg_right hb.1 (exp_pos _).le) (neg_nonpos.mpr hp.le))
    (by norm_num)) (zero_le_one.trans (budget_one hν hp hx t))

theorem centered_force {f m n r g u v B : ℝ} (hr : 0 ≤ r)
    (hf : 0 ≤ f - m ∧ f - m ≤ 2 * (n - m))
    (hm : u = g - 2*r*m) (hn : v = g - 2*r*n)
    (hu : |u| ≤ 8*B) (hv : |v| ≤ 8*B) :
    |r*f - g/2| ≤ 12*B := by
  have hl := mul_nonneg hr hf.1
  have hh := mul_le_mul_of_nonneg_left hf.2 hr
  rw [abs_le] at hu hv ⊢
  constructor <;> linarith only [hl,hh,hm,hn,hu.1,hu.2,hv.1,hv.2]

theorem diagonal (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) (hu : 4*b ≤ exp x)
    (t : ℝ) : |exp t * equalForce (entropy ν) t b b -
        (straightLog (entropy ν) t - pairLog (entropy ν) t)/2| ≤
      12*(a/exp x)^(-p)*budget (entropy ν) p x t := by
  obtain ⟨_,_,hc,_,hw⟩ := Prior.rectangle
  have hs := Plane.strip hν
  have hf := Plane.reflection hν
  have hi := Radial.unit_force (Plane.box hν) hs hf
    (Probe.Straight.Side.exterior hν) hc hw
  have h₁ := ha.trans_le hb
  have h₂ : b ≤ 4*b := by linarith only [h₁]
  have h₃ := h₁.trans_le h₂
  have h₄ : 4*b ≤ 1/2 := by linarith only [hu,hx]
  have h := (Radial.force_ordered hs hf hi (le_refl (1/4:ℝ)) t).fourfold h₁
    (by linarith only [hu,hx])
  rw [Radial.mean_eq _ _ h₁,Radial.mean_eq _ _ h₃] at h
  rw [mul_assoc]
  exact centered_force (exp_pos _).le h (Radial.slope_eq hs hf hi ⟨h₁,h₂.trans h₄⟩ t)
    (Radial.slope_eq hs hf hi ⟨h₃,h₄⟩ t)
    (by rw [← mul_assoc]; exact slope_band hν hp hx ha ⟨hb,h₂.trans hu⟩ t)
    (by rw [← mul_assoc]; exact slope_band hν hp hx ha ⟨hb.trans h₂,hu⟩ t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
