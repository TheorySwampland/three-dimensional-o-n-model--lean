module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chart.Geometry
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! The angular change costs only the supremum of the chart speed.
On a ray the radial density pays the full square of the radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chart

open Real Set MeasureTheory
open Loop.Probe.Tip.Chart

variable {p C B u : ℝ} {j : End}

theorem measurable_ratio (p : ℝ) (j : End) : Measurable (ratio p j) := by
  have ho : Measurable (other p) := measurable_const.mul
    (measurable_const.add (measurable_const.div (measurable_const.sub measurable_id)))
  cases j
  · exact (ho.div measurable_id).neg
  · exact (ho.div measurable_id).sub measurable_const

theorem angular (hp : Small p) (j : End)
    (hC : ∀ t ∈ range p j, |speed p j t| ≤ C) {g : ℝ → ℝ}
    (hg : Measurable g) (hb : ∀ k, g k ∈ Icc 0 B) :
    (∫ k in Ioc 1 2, g k) ≤ C * ∫ t in range p j, g (ratio p j t) := by
  let E := ratio p j '' range p j
  have hi : IntegrableOn g E := by
    have hfin := (isCompact_Icc.image_of_continuousOn (continuous_ratio hp j)).measure_lt_top
      (μ := volume)
    exact (integrableOn_const (C := B) hfin.ne).mono' hg.aestronglyMeasurable
      (.of_forall fun k => by rw [Real.norm_of_nonneg (hb k).1]; exact (hb k).2)
  have he : Ioc 1 2 ⊆ E := Ioc_subset_Icc_self.trans (cover hp j)
  have ht : IntegrableOn (fun t => g (ratio p j t)) (range p j) := by
    have hd := (hg.comp (measurable_ratio p j)).aestronglyMeasurable
      (μ := volume.restrict (range p j))
    refine (integrableOn_const (C := B) (measure_Icc_lt_top.ne)).mono' hd ?_
    exact .of_forall fun t => by rw [Real.norm_of_nonneg (hb _).1]; exact (hb _).2
  have hu : IntegrableOn (fun t => |speed p j t| * g (ratio p j t)) (range p j) := by
    have ha : Measurable (rate p) := measurable_const.mul
      (measurable_const.div ((measurable_const.sub measurable_id).pow_const 2))
    have ho : Measurable (other p) := measurable_const.mul
      (measurable_const.add (measurable_const.div (measurable_const.sub measurable_id)))
    have hs : Measurable (speed p j) := by
      have hd := ((ha.mul measurable_id).sub ho).div (measurable_id.pow_const 2)
      cases j
      · exact hd.neg
      · exact hd
    have hs' : Measurable (fun t => |speed p j t|) := by simpa only [Real.norm_eq_abs] using hs.norm
    refine (ht.const_mul C).mono' (hs'.mul (hg.comp (measurable_ratio p j))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet (range p j) from measurableSet_Icc)] with t ht'
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hb _).1)]
    exact mul_le_mul_of_nonneg_right (hC _ ht') (hb _).1
  refine (setIntegral_mono_set hi (.of_forall fun k => (hb k).1) (.of_forall fun _ ht => he ht)).trans ?_
  have hd (t) (ht : t ∈ range p j) := (derivative hp ht).hasDerivWithinAt (s := range p j)
  rw [show E = ratio p j '' range p j from rfl,
    integral_image_eq_integral_abs_deriv_smul (s := range p j) measurableSet_Icc hd (anti hp j).injOn,
    ← integral_const_mul]
  exact setIntegral_mono_on hu (ht.const_mul _) measurableSet_Icc fun t ht' =>
    mul_le_mul_of_nonneg_right (hC t ht') (hb _).1

theorem radial (hp : Small p) (j : End) (hu : 0 < u) {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (hb : ∀ k r, f k r ∈ Icc 0 B) :
    (∫ t in range p j, (u*t)^2 * f (ratio p j t) (u*t)) ≤
      ∫ r in Ioo (u*left p j) (u*right p j), r * f (ratio p j (r/u)) r := by
  let F := fun t => f (ratio p j t) (u*t)
  have hi : IntegrableOn F (range p j) := by
    have hm : Measurable F :=
      hf.comp ((measurable_ratio p j).prodMk (measurable_const.mul measurable_id))
    refine (integrableOn_const (C := B) measure_Icc_lt_top.ne).mono' hm.aestronglyMeasurable ?_
    exact .of_forall fun t => by
      rw [Real.norm_of_nonneg (hb _ _).1]
      exact (hb _ _).2
  have hg : IntegrableOn (fun t => (u*t)^2 * F t) (range p j) := by
    apply hi.continuousOn_mul (continuousOn_const.mul continuousOn_id |>.pow 2) isCompact_Icc
  have hh : IntegrableOn (fun t => u * (u*t * F t)) (range p j) := by
    exact (hi.continuousOn_mul (continuousOn_const.mul continuousOn_id) isCompact_Icc).const_mul u
  have he : (fun t => u*t) '' range p j = Icc (u*left p j) (u*right p j) :=
    (continuous_const.mul continuous_id).image_Icc_of_strictMono
      (fun _ _ h => mul_lt_mul_of_pos_left h hu)
  have hd (t) (_ : t ∈ range p j) :
      HasDerivWithinAt (fun v => u*v) u (range p j) t := by
    simpa only [id_eq,mul_one] using! ((hasDerivAt_id t).const_mul u).hasDerivWithinAt
      (s := range p j)
  have hj : InjOn (fun t => u*t) (range p j) := fun _ _ _ _ h => mul_left_cancel₀ hu.ne' h
  rw [← integral_Icc_eq_integral_Ioo,← he,integral_image_eq_integral_abs_deriv_smul (s := range p j) measurableSet_Icc hd hj]
  simp only [abs_of_pos hu,smul_eq_mul,mul_div_cancel_left₀ _ hu.ne']
  refine setIntegral_mono_on hg hh measurableSet_Icc fun t ht => ?_
  rw [sq,← mul_assoc u (u*t)]
  have ht₀ := hp.positive ht
  have hl : t ≤ 1 := (hp.radius ht).2.trans (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hu.le hl) (mul_pos hu ht₀).le) (hb _ _).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chart
