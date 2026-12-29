module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Relative.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Physical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a terminal aperture the mixed and convex tail bounds use
the same local allowance. The signed correction stays outside
the absolute error bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative

open MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope payment_nonneg)
open Loop Loop.Time
open NonGaussian (betaChi)
open Plane (entropy)

def price (p c : ℝ) := 6*π*(16 + Fixed.Relative.price p * (c/4)^(-p))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p c ε w a b R r : ℝ}
    {H Z : ℝ → ℝ}

theorem price_nonneg (hp : p ∈ Ioo (0:ℝ) 1) (hc : 0 < c) : 0 ≤ price p c := by
  have h := Fixed.Relative.price_pos hp
  unfold price
  positivity

private theorem combine {k P I O W Y : ℝ}
    (hk : k ∈ Icc (0:ℝ) (6*π)) (hP : 0 ≤ P) (hW : 0 ≤ W) (hY : 0 ≤ Y)
    (hI : |I| ≤ 16*W) (hO : |O| ≤ P*Y) :
    |k*(I+O)| ≤ 6*π*(16+P)*(Y+W) := by
  rw [abs_mul,abs_of_nonneg hk.1,mul_assoc (6*π)]
  exact mul_le_mul hk.2 ((abs_add_le I O).trans (by
    linarith only [hI,hO,hY,mul_nonneg hP hW])) (abs_nonneg _) (by positivity)

theorem point (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioo (0:ℝ) 1)
    (hε : ε ∈ Ioc (0:ℝ) (1/16)) (hn : ∀ t, 0 ≤ H t)
    (hi : ∀ a b, IntervalIntegrable H volume a b)
    (hz : ∀ a b, IntervalIntegrable Z volume a b)
    (hs : ∀ t, ∀ v ∈ Ioc 0 ε, |freeSlope (entropy ν) v t-Z t| ≤ 8*H t*(v/ε)^(-p))
    (hc : 0 < c) (hw : w ∈ Icc (c*ε) (ε/32)) (ha : a ∈ Icc (w/4) (w/2))
    (hb : b ∈ Icc w (2*w)) (hr : 0 < r) (hR : R ∈ Icc r (2*r)) :
    |error (entropy ν) b a R r - correction Z a R r| ≤
      price p c * (H (log r) + (∫ t in log r..log (R+2*r), H t) +
        Shoulder.payment (entropy ν) r r b) := by
  have hw' := (mul_pos hc hε.1).trans_le hw.1
  have ha' : 0 < a := by linarith only [ha.1,hw']
  have hb' := hw'.trans_le hb.1
  have hu : 16*b ≤ ε := by linarith only [hb.2,hw.2]
  have h₁ : b ≤ 1/16 := by linarith only [hε.2,hu]
  have h₂ : a ≤ b/2 := by linarith only [ha.2,hb.1]
  have h₃ : r < R+2*r := by linarith only [hr,hR.1]
  have hk : 2*π*((R+r)/r) ∈ Icc (0:ℝ) (6*π) := by
    have h₀ := hr.trans_le hR.1
    refine ⟨by positivity,?_⟩
    exact (mul_le_mul_of_nonneg_left (show (R+r)/r ≤ 3 from
      (div_le_iff₀ hr).mpr (by linarith only [hR.2])) (by positivity)).trans_eq (by ring)
  have hW := payment_nonneg (Plane.strip hν) hr r hb'
    (by linarith only [h₁,pi_gt_three])
  have hY := intervalIntegral.integral_nonneg (μ := volume) (log_le_log hr h₃.le)
    (fun t _ => hn t)
  have hP := Fixed.Relative.price_pos hp
  rw [identity (Plane.strip hν) hr hR.1 hz,price]
  refine combine hk (by positivity) hW (add_nonneg (hn _) hY) ?_ ?_
  · obtain ⟨_,_,h₀,_,hh⟩ := Prior.rectangle
    have hg := Radial.balance (Plane.box hν) (Plane.strip hν)
      (Probe.Straight.Side.exterior hν) h₀ hh
    have ht := Real.le_tan (half_pos ha').le
      (by linarith only [h₁,h₂,pi_gt_three])
    refine (Fixed.inner_tail (Plane.strip hν) hg hr hR.1 ha'
      (h₂.trans (half_le_self hb'.le)) h₁).trans (mul_le_mul_of_nonneg_right ?_ hW)
    exact (div_le_iff₀ ((half_pos ha').trans_le ht)).mpr
      (by linarith only [hb.2,ha.1,ht])
  have hq := rpow_le_rpow_of_nonpos (by positivity : 0 < c/4)
    (show c/4 ≤ a/ε from (le_div_iff₀ hε.1).mpr (by linarith only [hw.1,ha.1]))
    (neg_nonpos.mpr hp.1.le)
  have hu' : r/(R+2*r-r) ≤ 1 :=
    (div_le_one (sub_pos.mpr h₃)).mpr (by linarith only [hr,hR.1])
  have h₄ := (div_pos hr (sub_pos.mpr h₃)).le
  exact (Fixed.relative hν hp hε hn hi hz hs ⟨ha',h₂⟩ hu h₃ hr).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hq hP.le)
      (add_le_add le_rfl (mul_le_of_le_one_left hY hu'))
      (add_nonneg (hn _) (mul_nonneg h₄ hY)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative
end
