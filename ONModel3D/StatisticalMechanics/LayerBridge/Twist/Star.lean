module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Pin
public import ONModel3D.StatisticalMechanics.FixedCenter.Concentration
import Mathlib.MeasureTheory.Group.Integral

/-! Couple every marked site to its assigned common angle and pass to
fixed angles, os/vector/bridge.md, lines 54–59, and ising-ii/prism/joint.md,
lines 79–97. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open Filter MeasureTheory PhaseDiagram
open scoped Topology

variable {I K : Type} (T : Finset I) (r : I → K)

def star (t : ℝ) (a : K → Circle) (z : I → Circle) : ℝ :=
  Real.exp (t * ∑ i ∈ T, XY.re (z i / a (r i)))

theorem continuous_star (t : ℝ) :
    Continuous (fun p : (K → Circle) × (I → Circle) => star T r t p.1 p.2) := by
  unfold star
  refine (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)).rexp
  exact XY.continuous_re.comp (((continuous_apply i).comp continuous_snd).div'
    ((continuous_apply (r i)).comp continuous_fst))

theorem star_pos (t : ℝ) (a : K → Circle) (z : I → Circle) : 0 < star T r t a z :=
  Real.exp_pos _

theorem star_congr (t : ℝ) (a : K → Circle) (z w : I → Circle)
    (h : ∀ i ∈ T, z i = w i) : star T r t a z = star T r t a w :=
  congrArg (fun s => Real.exp (t * s)) (Finset.sum_congr rfl fun i hi => by rw [h i hi])

private theorem re_div_le (u v : Circle) : XY.re (u / v) ≤ XY.re (v / v) := by
  rw [div_self', show XY.re 1 = 1 by simp [XY.re]]
  exact (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)

private theorem eq_of_re_div_max {u v : Circle} (h : XY.re (u / v) = XY.re (v / v)) : u = v := by
  rw [div_self', show XY.re 1 = 1 by simp [XY.re]] at h
  apply div_eq_one.mp
  apply Circle.ext
  rw [Circle.coe_one]
  apply Complex.ext
  · exact h
  · apply Complex.abs_re_eq_norm.mp
    rw [Circle.norm_coe, show ((u / v : Circle) : ℂ).re = 1 from h, abs_one]

variable [Fintype I]

def scale (t : ℝ) : ℝ :=
  ∫ z : I → Circle, Real.exp (t * ∑ i ∈ T, XY.re (z i)) ∂XY.product I

theorem scale_pos (t : ℝ) : 0 < scale T t := by
  have hc : Continuous (fun z : I → Circle => ∑ i ∈ T, XY.re (z i)) :=
    continuous_finsetSum _ fun i _ => XY.continuous_re.comp (continuous_apply i)
  exact integral_exp_pos ((hc.const_mul t).rexp.integrable_of_hasCompactSupport
    (.of_compactSpace _))

theorem integral_star (t : ℝ) (a : K → Circle) :
    (∫ z, star T r t a z ∂XY.product I) = scale T t :=
  integral_div_right_eq_self (μ := XY.product I)
    (fun z => Real.exp (t * ∑ i ∈ T, XY.re (z i))) (a ∘ r)

variable [DecidableEq I]

theorem tendsto_star (a : K → Circle) {F : (I → Circle) → ℝ} (hF : Continuous F) :
    Tendsto (fun t : ℝ => (∫ z, F z * star T r t a z ∂XY.product I) / scale T t)
      atTop (𝓝 (pinned T F (a ∘ r))) := by
  let V (z : I → Circle) := ∑ i ∈ T, XY.re (z i / a (r i))
  have hc : Continuous V :=
    continuous_finsetSum _ fun i _ => XY.continuous_re.comp
      ((continuous_apply i).div' continuous_const)
  have hm (z : I → Circle) (i : I) (_ : i ∈ T) :
      XY.re (z i / a (r i)) ≤ XY.re ((a ∘ r) i / a (r i)) := re_div_le _ _
  have he (z : I → Circle) (hz : V z = V (a ∘ r)) : pinned T F z = pinned T F (a ∘ r) :=
    pinned_congr T F fun i hi => eq_of_re_div_max ((Finset.sum_eq_sum_iff_of_le (hm z)).mp hz i hi)
  have ht := FixedCenter.tendsto_tilted_of_max (XY.product I) hc (continuous_pinned T hF)
    (fun z => Finset.sum_le_sum (hm z)) he
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  have hs : Continuous (star T r t a) := continuous_curry a (continuous_star T r t)
  rw [integral_tilted]
  change (∫ z, (star T r t a z / ∫ w, star T r t a w ∂XY.product I) • pinned T F z
    ∂XY.product I) = _
  simp only [integral_star, smul_eq_mul, div_mul_eq_mul_div, integral_div,
    integral_pinned T hF hs (star_congr T r t a), mul_comm (F _) (star T r t a _)]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
