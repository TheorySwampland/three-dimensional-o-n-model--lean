module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Relative.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Relative
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Secant
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Relative

/-! Compare the disk and the curved shoulder using a common reference
slope. This reduces the error at the outer radius to the relative mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Glide

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed
open Equator.Loop.Time.Fixed.Glide

open MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open Potential.Slide (mean splitForce)

variable {L r X : ℝ}

theorem secant (hIn : Surface.Drift.Input) (τ : Length.Band) (hr : 0 < r) (hx : r ≤ X)
    (hL : L ∈ Ioc (0:ℝ) (1/4)) :
    (X-r) * mean (Same.force (Surface.entropy τ) r X) L =
      (∫ t in log r..log X, straightLog (Surface.entropy τ) t - pairLog (Surface.entropy τ) t -
        freeSlope (Surface.entropy τ) L t)/2 := by
  obtain ⟨_,_,hc,_,hw⟩ := hIn.panel τ
  have hs := Surface.strip τ
  have hf := Surface.entropy_reflection τ
  have he := Surface.Rim.exterior τ
  have hi := Radial.unit_force (Surface.partition τ) hs hf he hc hw
  obtain ⟨_,hk,hh⟩ := Radial.half_bound (Surface.partition τ) hs he hc hw
  have h₁ := slide_integral hs hf hi he hk hh hr hx hL
  let g (s : ℝ) := ∫ v in (0:ℝ)..L, Radial.cut (Surface.entropy τ) s L v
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Glide
end


noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Relative

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed
open Equator.Loop.Time.Fixed.Relative

open MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open Potential.Slide (mean)

variable {p ε δ b r X : ℝ}
    {H Z : ℝ → ℝ}

theorem mean_bound (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hε : ε ∈ Ioc (0:ℝ) (1/16)) (hn : ∀ t, 0 ≤ H t)
    (hi : ∀ a b, IntervalIntegrable H volume a b)
    (hz : ∀ a b, IntervalIntegrable Z volume a b)
    (hs : ∀ t, ∀ c ∈ Ioc 0 ε, |freeSlope (Surface.entropy τ) c t-Z t| ≤ 8*H t*(c/ε)^(-p))
    (hδ : 0 < δ) (hb : b ∈ Icc δ ε) (hx : r < X) (hr : 0 < r) :
    |r * mean (Same.force (Surface.entropy τ) r X) b - r/(2*(X-r)) *
      (∫ t in log r..log X, straightLog (Surface.entropy τ) t - pairLog (Surface.entropy τ) t - Z t)| ≤
        4*(δ/ε)^(-p) * (r/(X-r)*(∫ t in log r..log X, H t)) := by
  have hb' := hδ.trans_le hb.1
  have hε' := hε.1
  have hd := sub_pos.mpr hx
  have hX := log_le_log hr hx.le
  have hm := Surface.Fixed.Glide.secant hIn τ hr hx.le
    (show b ∈ Ioc (0:ℝ) (1/4) from ⟨hb',by linarith only [hε.2,hb.2]⟩)
  let S := Surface.entropy τ
  let G (t : ℝ) := straightLog S t - pairLog S t
  let F (t : ℝ) := Z t - freeSlope S b t
  have hg : IntervalIntegrable G volume (log r) (log X) :=
    ((Probe.Straight.ceiling_continuous (Surface.strip τ)).sub
      (Probe.Straight.reading_continuous (Surface.strip τ))).intervalIntegrable _ _
  have hu := Surface.Drift.slope_integrable hIn τ b (log r) (log X)
  have hv := hz (log r) (log X)
  have hf : IntervalIntegrable F volume (log r) (log X) := hv.sub hu
  have he : r * mean (Same.force S r X) b - r/(2*(X-r)) *
        (∫ t in log r..log X, G t - Z t) =
      r/(2*(X-r)) * (∫ t in log r..log X, F t) := by
    change (X-r) * mean (Same.force S r X) b =
      (∫ t in log r..log X, G t - freeSlope S b t)/2 at hm
    rw [intervalIntegral.integral_sub hg hu] at hm
    rw [intervalIntegral.integral_sub hg hv]
    unfold F
    rw [intervalIntegral.integral_sub hv hu]
    field_simp
    linarith only [hm]
  have hf' : (∫ t in log r..log X, |F t|) ≤
      8*(δ/ε)^(-p) * (∫ t in log r..log X, H t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hX hf.abs ((hi _ _).const_mul _) ?_
    intro t _
    dsimp only [F,S]
    rw [abs_sub_comm]
    refine (hs t b ⟨hb',hb.2⟩).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (div_pos hδ hε')
        (div_le_div_of_nonneg_right hb.1 hε'.le) (neg_nonpos.mpr hp.le))
      (by norm_num)) (hn _)
  change |r * mean (Same.force S r X) b - r/(2*(X-r)) *
    (∫ t in log r..log X, G t - Z t)| ≤ _
  rw [he,abs_mul,abs_of_pos (show 0 < r/(2*(X-r)) by positivity)]
  exact (mul_le_mul_of_nonneg_left
    ((intervalIntegral.abs_integral_le_integral_abs hX).trans hf') (by positivity)).trans_eq
      (by rw [mul_comm 2 (X-r),← div_div]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Relative
end


noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed

open MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open Potential.Slide (mean)

variable {p ε δ b r X : ℝ}
    {H Z : ℝ → ℝ}

theorem relative (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioo (0:ℝ) 1)
    (hε : ε ∈ Ioc (0:ℝ) (1/16)) (hn : ∀ t, 0 ≤ H t)
    (hi : ∀ a b, IntervalIntegrable H volume a b)
    (hz : ∀ a b, IntervalIntegrable Z volume a b)
    (hs : ∀ t, ∀ c ∈ Ioc 0 ε, |freeSlope (Surface.entropy τ) c t-Z t| ≤ 8*H t*(c/ε)^(-p))
    (hδ : δ ∈ Ioc 0 (b/2)) (hb : 16*b ≤ ε) (hx : r < X) (hr : 0 < r) :
    |outer (Surface.entropy τ) r X b δ + single (Surface.entropy τ) r b δ -
      (straightLog (Surface.entropy τ) (log r)-pairLog (Surface.entropy τ) (log r)-cos δ*Z (log r)) +
      r/(2*(X-r)) * (∫ t in log r..log X,
        straightLog (Surface.entropy τ) t - pairLog (Surface.entropy τ) t - Z t)| ≤
      Relative.price p * (δ/ε)^(-p) * (H (log r) + r/(X-r)*(∫ t in log r..log X, H t)) := by
  obtain ⟨_,_,hc,_,hw⟩ := hIn.panel τ
  have h₁ := Surface.strip τ
  have h₂ := Surface.entropy_reflection τ
  have h₃ := Radial.unit_force (Surface.partition τ) h₁ h₂
    (Surface.Rim.exterior τ) hc hw
  have ha : exp (log r) ≤ X := (exp_log hr).trans_le hx.le
  have hb' : 0 < b := by linarith only [hδ.1,hδ.2]
  have hj := Relative.pair h₁ h₂ h₃ hp hε (hn _) (hs _) ha hδ hb
  have hk := Relative.compare h₁ h₂ h₃ hp hε (hn _) (hs _) ha hb' hb
  rw [exp_log hr] at hj hk
  have hm := Surface.Fixed.Relative.mean_bound hIn τ hp.1 hε hn hi hz hs hδ.1
    (show b ∈ Icc δ ε from ⟨by linarith only [hδ.2,hb'],by linarith only [hb,hb']⟩) hx hr
  have ht := Surface.Fixed.Relative.mean_bound hIn τ hp.1 hε hn hi hz hs hδ.1
    (show 4*b ∈ Icc δ ε from ⟨by linarith only [hδ.2,hb'],by linarith only [hb,hb']⟩) hx hr
  have hε' := hε.1
  have hδ' := hδ.1
  have hq := rpow_le_rpow_of_nonpos (div_pos hδ' hε')
    (div_le_div_of_nonneg_right (show δ ≤ b by linarith only [hδ.2,hb']) hε'.le)
    (neg_nonpos.mpr hp.1.le)
  have hn' := hn (log r)
  have hu := intervalIntegral.integral_nonneg (μ := volume) (log_le_log hr hx.le) (fun t _ => hn t)
  have hv := sub_pos.mpr hx
  rw [mul_assoc (Relative.price p),mul_add ((δ/ε)^(-p))]
  rw [mul_assoc 4] at hm ht
  refine Equator.Loop.Time.Fixed.Relative.collect (F := r * Same.force (Surface.entropy τ) r X b b) hp (by positivity) (by positivity) ?_ ?_ hm ht
  · exact hj.trans_eq (by ring)
  refine hk.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (Quarter.K_nonneg hp.1 hp.2)))
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (8:ℝ)^p * H (log r)))
    (by norm_num : (0:ℝ) ≤ 456)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed
end
