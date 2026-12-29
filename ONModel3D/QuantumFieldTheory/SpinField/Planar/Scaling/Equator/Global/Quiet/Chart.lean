module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chart.Jacobian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-! Move from logarithmic radii to rays of the two endpoint charts.
The shift by minus the logarithm of the active radius costs at most
four units. The resulting strip is independent of the chart parameter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chart

open Set Real MeasureTheory
open Loop.Probe.Tip.Chart

variable {p T B D : ℝ} {j : End} {f : ℝ → ℝ → ℝ}

private theorem rect (hf : Measurable (Function.uncurry f)) (hb : ∀ k r, f k r ∈ Icc 0 B)
    {a b c d : ℝ} {k r : ℝ × ℝ → ℝ} (hk : Measurable k) (hr : Continuous r) :
    Integrable (fun z => (r z)^2 * f (k z) (r z))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  rw [Measure.prod_restrict]
  have hc := (isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := c) (b := d))
  have hi : IntegrableOn (fun z => f (k z) (r z)) (Icc a b ×ˢ Icc c d)
      (volume.prod volume) := by
    have hm : Measurable (fun z => f (k z) (r z)) := hf.comp (hk.prodMk hr.measurable)
    refine (integrableOn_const (C := B) hc.measure_lt_top.ne).mono' hm.aestronglyMeasurable ?_
    exact .of_forall fun z => by
      rw [Real.norm_of_nonneg (hb _ _).1]
      exact (hb _ _).2
  exact hi.continuousOn_mul (hr.pow 2).continuousOn hc

private theorem translate {g : ℝ → ℝ} (h : ∀ y, 0 ≤ g y)
    (s : ℝ) (hT : 0 ≤ T) (hp : Small p) {t : ℝ} (ht : t ∈ range p j)
    (hi : IntegrableOn g (Icc s (s+T+4))) :
    (∫ x in Icc 0 T, g (s-log t+x)) ≤ ∫ y in Icc s (s+T+4), g y := by
  have hr := hp.radius ht
  have hu := log_nonpos (hp.positive ht).le (show t ≤ 1 from hr.2.trans (by norm_num))
  have hl : -4 ≤ log t := by
    rw [← exp_le_exp, exp_log (hp.positive ht),exp_neg]
    refine le_trans ?_ hr.1
    rw [inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp (4:ℝ)]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_add_left,intervalIntegral.integral_of_le
      (add_le_add_right hT _),← integral_Icc_eq_integral_Ioc]
  exact setIntegral_mono_set hi (.of_forall h) (.of_forall fun _ hx =>
    ⟨le_trans (by linarith only [hu]) hx.1,hx.2.trans (by linarith only [hl])⟩)

private theorem strip (hp : Small p) (j : End) (s : ℝ) (hT : 0 ≤ T)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ k r, f k r ∈ Icc 0 B)
    (hd : ∀ u > (0:ℝ), (∫ r in Ioo (u*left p j) (u*right p j),
      r * f (ratio p j (r/u)) r) ≤ D) :
    (∫ t in range p j, ∫ x in Icc 0 T, (exp (s+x))^2 * f (ratio p j t) (exp (s+x))) ≤
      (T+4)*D := by
  let F (t y : ℝ) := (exp y*t)^2 * f (ratio p j t) (exp y*t)
  let X := Icc s (s+T+4)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (range p j)).prod (volume.restrict X)) :=
    rect hf hb ((measurable_ratio p j).comp measurable_fst)
      ((continuous_exp.comp continuous_snd).mul continuous_fst)
  have hi' : ∀ t, IntegrableOn (F t) X := by
    intro t
    have hm : Measurable (fun y => f (ratio p j t) (exp y*t)) :=
      hf.comp (measurable_const.prodMk (measurable_id.exp.mul measurable_const))
    have hu : IntegrableOn (fun y => f (ratio p j t) (exp y*t)) X := by
      refine (integrableOn_const (C := B) measure_Icc_lt_top.ne).mono' hm.aestronglyMeasurable ?_
      exact .of_forall fun y => by rw [Real.norm_of_nonneg (hb _ _).1]; exact (hb _ _).2
    exact hu.continuousOn_mul (continuous_exp.mul continuous_const |>.pow 2).continuousOn isCompact_Icc
  have hk : Integrable (Function.uncurry (fun t x =>
      (exp (s+x))^2 * f (ratio p j t) (exp (s+x))))
      ((volume.restrict (range p j)).prod (volume.restrict (Icc 0 T))) :=
    rect hf hb ((measurable_ratio p j).comp measurable_fst) (continuous_exp.comp (continuous_const.add continuous_snd))
  refine le_trans (setIntegral_mono_on hk.integral_prod_left hi.integral_prod_left
    measurableSet_Icc ?_) ?_
  · intro t ht
    have ht' := hp.positive ht
    have he (x : ℝ) : exp (s-log t+x)*t = exp (s+x) := by
      rw [show s-log t+x = s+x-log t by ring,exp_sub,exp_log ht',div_mul_cancel₀ _ ht'.ne']
    have hn (y : ℝ) : 0 ≤ F t y := mul_nonneg (sq_nonneg _) (hb _ _).1
    simpa only [X,F,he,Function.uncurry] using! translate hn s hT hp ht (hi' t)
  · change (∫ t in range p j, ∫ y in X, F t y) ≤ _
    rw [integral_integral_swap hi]
    refine le_trans (setIntegral_mono_on hi.integral_prod_right
      (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      (fun y _ => (radial hp j (exp_pos y) hf hb).trans (hd _ (exp_pos y)))) ?_
    unfold X
    rw [setIntegral_const,volume_real_Icc,smul_eq_mul,
      show s+T+4-s = T+4 by ring,max_eq_left (by positivity)]

theorem transport (hp : Small p) (j : End) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ → ℝ) (B D s : ℝ),
      Measurable (Function.uncurry f) → (∀ k r, f k r ∈ Icc 0 B) → 0 ≤ D →
      (∀ u > (0:ℝ), (∫ r in Ioo (u*left p j) (u*right p j),
        r * f (ratio p j (r/u)) r) ≤ D) →
      (∫ x in Ioc 0 T, ∫ k in Ioc 1 2, (exp (s+x))^2 * f k (exp (s+x))) ≤ C*D := by
  obtain ⟨C,hc,hC⟩ := bounded hp j
  refine ⟨C*(T+4),by positivity,?_⟩
  intro f B D s hf hb _ hd
  have hi : Integrable (Function.uncurry (fun x k => (exp (s+x))^2 * f k (exp (s+x))))
      ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 1 2))) :=
    rect hf hb measurable_snd (continuous_exp.comp (continuous_const.add continuous_fst))
  have hi' := hi.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono
    Ioc_subset_Icc_self le_rfl))
  have hk : Integrable (Function.uncurry (fun x t =>
      (exp (s+x))^2 * f (ratio p j t) (exp (s+x))))
      ((volume.restrict (Icc 0 T)).prod (volume.restrict (range p j))) :=
    rect hf hb ((measurable_ratio p j).comp measurable_snd) (continuous_exp.comp (continuous_const.add continuous_fst))
  rw [← integral_Icc_eq_integral_Ioc,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (strip hp j s hT hf hb hd) hc)
  rw [← integral_integral_swap hk,← integral_const_mul]
  refine setIntegral_mono_on hi'.integral_prod_left (hk.integral_prod_left.const_mul _)
    measurableSet_Icc ?_
  intro x _
  let g (k : ℝ) := (exp (s+x))^2 * f k (exp (s+x))
  have hg : Measurable g := (hf.comp (measurable_id.prodMk measurable_const)).const_mul _
  exact angular hp j hC (B := (exp (s+x))^2*B) hg fun k =>
    ⟨mul_nonneg (sq_nonneg _) (hb _ _).1,mul_le_mul_of_nonneg_left (hb _ _).2 (sq_nonneg _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chart
