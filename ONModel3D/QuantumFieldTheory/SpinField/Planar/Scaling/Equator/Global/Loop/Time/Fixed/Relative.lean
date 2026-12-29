module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Relative.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Relative.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The measured convex cap and the single shoulder have a common
reference. On two distinct radii the remaining term is the integral
of the same straight and pair rates, relative to the prescribed slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open Potential.Slide (mean)
open NonGaussian (betaChi)
open Plane (entropy)

namespace Relative

def price (p : ℝ) := (288 + 456 * Quarter.K p) * (8:ℝ)^p + 20

theorem price_pos {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : 0 < price p := by
  have h := Quarter.K_nonneg hp.1 hp.2
  unfold price
  positivity

private theorem collect {p A F M N T U V : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (ha : |A+F| ≤ 288 * ((8:ℝ)^p * U))
    (hf : |F-M| ≤ 2*(N-M) + Quarter.K p * (456 * ((8:ℝ)^p * U)))
    (hm : |M-T| ≤ 4*V) (hn : |N-T| ≤ 4*V) :
    |A+T| ≤ price p * (U+V) := by
  have hk := Quarter.K_nonneg hp.1 hp.2
  have hw : 0 ≤ (288+456*Quarter.K p)*(8:ℝ)^p*V := by positivity
  rw [abs_le] at ha hf hm hn ⊢
  unfold price
  constructor <;> linarith only [ha.1,ha.2,hf.1,hf.2,hm.1,hm.2,hn.2,hu,hw]

end Relative

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p ε δ b r X : ℝ}
    {H Z : ℝ → ℝ}

theorem relative (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioo (0:ℝ) 1)
    (hε : ε ∈ Ioc (0:ℝ) (1/16)) (hn : ∀ t, 0 ≤ H t)
    (hi : ∀ a b, IntervalIntegrable H volume a b)
    (hz : ∀ a b, IntervalIntegrable Z volume a b)
    (hs : ∀ t, ∀ c ∈ Ioc 0 ε, |freeSlope (entropy ν) c t-Z t| ≤ 8*H t*(c/ε)^(-p))
    (hδ : δ ∈ Ioc 0 (b/2)) (hb : 16*b ≤ ε) (hx : r < X) (hr : 0 < r) :
    |outer (entropy ν) r X b δ + single (entropy ν) r b δ -
      (straightLog (entropy ν) (log r)-pairLog (entropy ν) (log r)-cos δ*Z (log r)) +
      r/(2*(X-r)) * (∫ t in log r..log X,
        straightLog (entropy ν) t - pairLog (entropy ν) t - Z t)| ≤
      Relative.price p * (δ/ε)^(-p) * (H (log r) + r/(X-r)*(∫ t in log r..log X, H t)) := by
  obtain ⟨_,_,hc,_,hw⟩ := Prior.rectangle
  have h₁ := Plane.strip hν
  have h₂ := Plane.reflection hν
  have h₃ := Radial.unit_force (Plane.box hν) h₁ h₂
    (Probe.Straight.Side.exterior hν) hc hw
  have ha : exp (log r) ≤ X := (exp_log hr).trans_le hx.le
  have hb' : 0 < b := by linarith only [hδ.1,hδ.2]
  have hj := Relative.pair h₁ h₂ h₃ hp hε (hn _) (hs _) ha hδ hb
  have hk := Relative.compare h₁ h₂ h₃ hp hε (hn _) (hs _) ha hb' hb
  rw [exp_log hr] at hj hk
  have hm := Relative.mean_bound hν hp.1 hε hn hi hz hs hδ.1
    (show b ∈ Icc δ ε from ⟨by linarith only [hδ.2,hb'],by linarith only [hb,hb']⟩) hx hr
  have ht := Relative.mean_bound hν hp.1 hε hn hi hz hs hδ.1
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
  refine Relative.collect (F := r * Same.force (entropy ν) r X b b) hp (by positivity) (by positivity) ?_ ?_ hm ht
  · exact hj.trans_eq (by ring)
  refine hk.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (Quarter.K_nonneg hp.1 hp.2)))
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (8:ℝ)^p * H (log r)))
    (by norm_num : (0:ℝ) ≤ 456)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
