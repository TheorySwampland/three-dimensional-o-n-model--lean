module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A lower interval of the aperture law controls the difference between
an interior sector mean and the signed power profile. -/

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

open Potential.Power (law probability)

def price (p : ℝ) : ℝ := 32/p + 520

theorem price_pos (hp : 0 < p) : 0 < price p := by
  unfold price
  positivity

theorem band (hb : b ∈ Icc (exp x/32) (exp x/8)) : b ∈ Ioc (0:ℝ) (exp x) :=
  ⟨(show 0 < exp x/32 by positivity).trans_le hb.1,hb.2.trans (by linarith only [exp_pos x])⟩

private theorem gap (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (t : ℝ) :
    Radial.mean (entropy ν) (exp x) t t - Radial.mean (entropy ν) (exp x/32) t t ≤
      32*(Radial.mean (entropy ν) (exp x) t t - profile (entropy ν) p (t,x)) := by
  let _ := probability hp.1
  obtain ⟨C,_,hc⟩ := linear hν
  let f (z : ℝ) := Radial.mean (entropy ν) (exp x) t t - Radial.mean (entropy ν) (exp x*z) t t
  have hi := mix_integrable hp.1 (mean_slice (Plane.strip hν) t)
    (fun u hu => (le_add_of_nonneg_right (abs_nonneg _)).trans (hc t u hu)) hx
  have hs := Radial.sector (Plane.strip hν) (force_data hν).2.1
  have hm : AntitoneOn f (Ioc 0 1) := fun _ hz _ hy h => sub_le_sub_left
    (hs.order t t (time_aperture hx hz) (time_aperture hx hy)
      (mul_le_mul_of_nonneg_left h (exp_pos x).le)) _
  have hn (z : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) : 0 ≤ f z := sub_nonneg.mpr
    (hs.order t t (time_aperture hx hz) ⟨exp_pos _,hx⟩ (mul_le_of_le_one_right (exp_pos _).le hz.2))
  have hv : (1/32:ℝ) ∈ Ioc (0:ℝ) 1 := by norm_num
  have hg := Fixed.prefix (f := f) hp.1 hv ((integrable_const _).sub hi) hn hm
  have hh : (1/32:ℝ) ≤ (1/32:ℝ)^p := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hv.1 hv.2
      (show p ≤ 1 by linarith only [hp.2])
  have hk := (mul_le_mul_of_nonneg_right hh (hn _ hv)).trans hg
  simp only [f] at hk
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    ← mul_div_assoc,mul_one] at hk
  unfold profile mix
  linarith only [hk]

theorem quantile (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (hb : b ∈ Icc (exp x/32) (exp x/8)) (t : ℝ) :
    |Radial.mean (entropy ν) b t t - profile (entropy ν) p (t,x)| ≤
      price p * budget (entropy ν) p x t := by
  have hs := Radial.sector (Plane.strip hν) (force_data hν).2.1
  have hy := band hb
  have hz : exp x ∈ Ioc (0:ℝ) (1/16) := ⟨exp_pos _,hx⟩
  have hd := hs.order t t (show exp x/32 ∈ Ioc (0:ℝ) (1/16) from
    ⟨by positivity,hb.1.trans (hy.2.trans hx)⟩) ⟨hy.1,hy.2.trans hx⟩ hb.1
  have hu := hs.order t t ⟨hy.1,hy.2.trans hx⟩ hz hy.2
  have hg := gap hν hp hx t
  have ha := angle_le hν hp.1 hx t
  rw [angleRate] at ha
  have hl : Radial.mean (entropy ν) (exp x) t t - profile (entropy ν) p (t,x) ≤
      budget (entropy ν) p x t / p := (le_div_iff₀ hp.1).mpr (by rw [mul_comm]; exact ha)
  have ht : price p * budget (entropy ν) p x t =
      32*(budget (entropy ν) p x t/p) + 520*budget (entropy ν) p x t := by
    rw [price,add_mul,div_mul_eq_mul_div,mul_div_assoc]
  rw [ht]
  have hn := zero_le_one.trans (budget_one hν hp.1 hx t)
  have hi := div_nonneg hn hp.1.le
  exact abs_le.mpr ⟨by linarith only [hd,hu,hg,hl,hn],by linarith only [hu,hl,hn,hi]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed
end
