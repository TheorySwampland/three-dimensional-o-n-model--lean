module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Quantile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Budget.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Pi.Bounds

/-! Convert an interior mixed angle into a slope error. A rectangular
integral of the radial work has the same sign on every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Mixed

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed
open Equator.Loop.Time.Fixed.Mixed

open Filter MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Selection.WingMotion (freeSlope)

variable {p x b t u : ℝ}

open Potential.Power (law probability)

private theorem gap (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (t : ℝ) :
    Radial.mean (Surface.entropy τ) (exp x) t t - Radial.mean (Surface.entropy τ) (exp x/32) t t ≤
      32*(Radial.mean (Surface.entropy τ) (exp x) t t - Equator.Loop.Time.profile (Surface.entropy τ) p (t,x)) := by
  let _ := probability hp.1
  obtain ⟨C,_,hc⟩ := Surface.Drift.linear hIn τ
  let f (z : ℝ) := Radial.mean (Surface.entropy τ) (exp x) t t - Radial.mean (Surface.entropy τ) (exp x*z) t t
  have hi := mix_integrable hp.1 (mean_slice (Surface.strip τ) t)
    (fun u hu => (le_add_of_nonneg_right (abs_nonneg _)).trans (hc t u hu)) hx
  have hs := Radial.sector (Surface.strip τ) (Surface.Drift.force_data hIn τ).2.1
  have hm : AntitoneOn f (Ioc 0 1) := fun _ hz _ hy h => sub_le_sub_left
    (hs.order t t (time_aperture hx hz) (time_aperture hx hy)
      (mul_le_mul_of_nonneg_left h (exp_pos x).le)) _
  have hn (z : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) : 0 ≤ f z := sub_nonneg.mpr
    (hs.order t t (time_aperture hx hz) ⟨exp_pos _,hx⟩ (mul_le_of_le_one_right (exp_pos _).le hz.2))
  have hv : (1/32:ℝ) ∈ Ioc (0:ℝ) 1 := by norm_num
  have hg := Equator.Loop.Time.Fixed.prefix (f := f) hp.1 hv ((integrable_const _).sub hi) hn hm
  have hh : (1/32:ℝ) ≤ (1/32:ℝ)^p := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hv.1 hv.2
      (show p ≤ 1 by linarith only [hp.2])
  have hk := (mul_le_mul_of_nonneg_right hh (hn _ hv)).trans hg
  simp only [f] at hk
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    ← mul_div_assoc,mul_one] at hk
  unfold Equator.Loop.Time.profile mix
  linarith only [hk]

theorem quantile (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (hb : b ∈ Icc (exp x/32) (exp x/8)) (t : ℝ) :
    |Radial.mean (Surface.entropy τ) b t t - Equator.Loop.Time.profile (Surface.entropy τ) p (t,x)| ≤
      Equator.Loop.Time.Fixed.Mixed.price p * budget (Surface.entropy τ) p x t := by
  have hs := Radial.sector (Surface.strip τ) (Surface.Drift.force_data hIn τ).2.1
  have hy := band hb
  have hz : exp x ∈ Ioc (0:ℝ) (1/16) := ⟨exp_pos _,hx⟩
  have hd := hs.order t t (show exp x/32 ∈ Ioc (0:ℝ) (1/16) from
    ⟨by positivity,hb.1.trans (hy.2.trans hx)⟩) ⟨hy.1,hy.2.trans hx⟩ hb.1
  have hu := hs.order t t ⟨hy.1,hy.2.trans hx⟩ hz hy.2
  have hg := gap hIn τ hp hx t
  have ha := angle_le hIn τ hp.1 hx t
  rw [angleRate] at ha
  have hl : Radial.mean (Surface.entropy τ) (exp x) t t - Equator.Loop.Time.profile (Surface.entropy τ) p (t,x) ≤
      budget (Surface.entropy τ) p x t / p := (le_div_iff₀ hp.1).mpr (by rw [mul_comm]; exact ha)
  have ht : Equator.Loop.Time.Fixed.Mixed.price p * budget (Surface.entropy τ) p x t =
      32*(budget (Surface.entropy τ) p x t/p) + 520*budget (Surface.entropy τ) p x t := by
    rw [Equator.Loop.Time.Fixed.Mixed.price,add_mul,div_mul_eq_mul_div,mul_div_assoc]
  rw [ht]
  have hn := zero_le_one.trans (budget_one hIn τ hp.1 hx t)
  have hi := div_nonneg hn hp.1.le
  exact abs_le.mpr ⟨by linarith only [hd,hu,hg,hl,hn],by linarith only [hu,hl,hn,hi]⟩


open UniqueCFT.Selection.WingMotion (payment_nonneg)
open Shoulder (payment)

theorem work_pos (_hIn : Surface.Drift.Input) (τ : Length.Band) (hb : b ∈ Ioc (0:ℝ) (1/16)) (s : ℝ) :
    0 ≤ work (Surface.entropy τ) b s :=
  payment_nonneg (Surface.strip τ) (exp_pos s) _ hb.1
    (by linarith only [hb.2,pi_gt_three])

private theorem edge (hIn : Surface.Drift.Input) (τ : Length.Band) (hb : b ∈ Ioc (0:ℝ) (1/16))
    (htu : t ≤ u) (y : ℝ) :
    π/2 * (∫ s in t..u, freeSlope (Surface.entropy τ) b s) ≤
      Radial.mean (Surface.entropy τ) b u y - Radial.mean (Surface.entropy τ) b t y := by
  obtain ⟨hi,hg,_,hf⟩ := Surface.Drift.force_data hIn τ
  obtain ⟨_,_,hc,_,hw⟩ := hIn.panel τ
  have he := Surface.Rim.exterior τ
  obtain ⟨_,hd,hh⟩ := Radial.half_bound (Surface.partition τ) (Surface.strip τ) he hc hw
  rw [Variation.increment (Surface.strip τ) he hd hh hi hg hf hb (by norm_num)]
  refine le_add_of_nonneg_right (mul_nonneg pi_pos.le ?_)
  exact intervalIntegral.integral_nonneg htu fun s _ =>
    payment_nonneg (Surface.strip τ) (exp_pos s) _ hb.1 (by linarith only [hb.2,pi_gt_three])

theorem square (hIn : Surface.Drift.Input) (τ : Length.Band) (hb : b ∈ Ioc (0:ℝ) (1/16))
    (htu : t ≤ u) :
    |Radial.mean (Surface.entropy τ) b t u - Radial.mean (Surface.entropy τ) b t t| ≤
      π/2 * (∫ s in t..u, |freeSlope (Surface.entropy τ) b s|) +
        2*π * (∫ s in t..u, work (Surface.entropy τ) b s) := by
  have h₁ := edge hIn τ hb htu t
  rw [Variation.symmetric (Surface.Drift.force_data hIn τ).2.1 hb u t] at h₁
  have h₂ := edge hIn τ hb htu u
  have h₃ := Surface.Drift.plane hIn τ hb t u
  unfold flux at h₃
  rw [intervalIntegral.integral_add ((Surface.Drift.slope_integrable hIn τ b t u).const_mul π)
    ((Surface.Drift.price_integrable hIn τ hb t u).const_mul (2*π)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h₃
  have hi := intervalIntegral.abs_integral_le_integral_abs htu
    (μ := volume) (f := freeSlope (Surface.entropy τ) b)
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hi).1 pi_pos.le
  have hr := mul_le_mul_of_nonneg_left (abs_le.mp hi).2 pi_pos.le
  have hw := mul_nonneg pi_pos.le
    (intervalIntegral.integral_nonneg (μ := volume) htu (fun s _ => work_pos hIn τ hb s))
  exact abs_le.mpr ⟨by linarith only [h₁,hl,hw],by linarith only [h₂,h₃,hr]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Mixed
end
