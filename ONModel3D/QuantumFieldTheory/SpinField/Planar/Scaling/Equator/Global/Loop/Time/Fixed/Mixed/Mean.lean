module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Quantile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds

/-! The signed diagonal profile and the measured unequal-radius mean
are compared at one fixed interior aperture, before averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed

open Filter MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Selection.WingMotion (freeSlope)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x b t u : ℝ}

theorem valid (hx : exp x ≤ 1/16) (hb : b ∈ Icc (exp x/32) (exp x/8)) :
    b ∈ Ioc (0:ℝ) (1/16) := ⟨(band hb).1,(band hb).2.trans hx⟩

theorem price_large (hp : 0 < p) : 520 ≤ price p :=
  le_add_of_nonneg_left (div_nonneg (by norm_num) hp.le)

private theorem free (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (hb : b ∈ Icc (exp x/32) (exp x/8)) (s : ℝ) :
    |freeSlope (entropy ν) b s| ≤ 256 * budget (entropy ν) p x s := by
  have hh := band hb
  have ht : 1/32 ≤ b/exp x := (le_div_iff₀ (exp_pos _)).mpr (by
    rw [one_div,inv_mul_eq_div]; exact hb.1)
  have hi := div_nonneg hh.1.le (exp_pos x).le
  have hj := (div_le_one (exp_pos _)).mpr hh.2
  have hv : b/exp x ≤ (b/exp x)^p := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge (div_pos hh.1 (exp_pos _)) hj
      (show p ≤ 1 by linarith only [hp.2])
  have hw : (b/exp x)^(-p) ≤ 32 := by
    rw [rpow_neg hi,inv_le_comm₀ (rpow_pos_of_pos (div_pos hh.1 (exp_pos _)) p)
      (by norm_num),← one_div]
    exact ht.trans hv
  exact (slope_bound hν hp.1 hx hh s).trans (mul_le_mul_of_nonneg_right
    (by linarith only [hw]) (zero_le_one.trans (budget_one hν hp.1 hx s)))

private theorem price_rate {G Y W : ℝ} (hg : G ≤ 256*Y) (hy : 0 ≤ Y) (hw : 0 ≤ W)
    (hp : 0 < p) :
    π/2 * G + 2*π * W ≤ price p * (Y+W) := by
  have hh := mul_le_mul_of_nonneg_left hg pi_pos.le
  linarith only [hh,mul_le_mul_of_nonneg_right pi_lt_four.le hy,
    mul_le_mul_of_nonneg_right pi_lt_four.le hw,mul_le_mul_of_nonneg_right
      (price_large hp) (add_nonneg hy hw),hy,hw]

theorem mean (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (hb : b ∈ Icc (exp x/32) (exp x/8)) (htu : t ≤ u) :
    |Radial.mean (entropy ν) b t u - profile (entropy ν) p (t,x)| ≤
      price p * budget (entropy ν) p x t +
        price p * ∫ s in t..u, (budget (entropy ν) p x s + work (entropy ν) b s) := by
  have hi : IntervalIntegrable (fun s => |freeSlope (entropy ν) b s|) volume t u := by
    simpa only [Real.norm_eq_abs] using (slope_integrable hν b t u).norm
  have hw := price_integrable hν (valid hx hb) t u
  have hy := budget_integrable hν hp.1 hx t u
  refine (abs_sub_le _ (Radial.mean (entropy ν) b t t) _).trans ?_
  rw [add_comm]
  refine add_le_add (quantile hν hp hx hb t) ((square hν (valid hx hb) htu).trans ?_)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi.const_mul _) (hw.const_mul _),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on htu ((hi.const_mul _).add (hw.const_mul _))
    ((hy.add hw).const_mul _) (fun s _ => price_rate (free hν hp hx hb s)
      (zero_le_one.trans (budget_one hν hp.1 hx s)) (work_pos hν (valid hx hb) s) hp.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed
end
