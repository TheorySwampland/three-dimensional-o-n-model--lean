module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Inner
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Square
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Averaging the unobserved inner shoulder against length measure costs
at most the diagonal work in the opening law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed

open Real Set MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder (left point rise)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x a t u : ℝ}

private theorem measurable_clip {S : Finset Sweep.Site → ℝ} {r a : ℝ}
    {G : ℝ → ℝ → ℝ} (ha : 0 ≤ a) (hm : Measurable (Function.uncurry G)) :
    Measurable (fun b => clip S r a (G b)) := by
  simp only [clip,intervalIntegral.integral_of_le ha]
  exact measurable_const.mul (((measurable_sin.comp measurable_snd).mul
    (measurable_const.sub hm)).stronglyMeasurable.integral_prod_right.measurable)

private theorem measurable_inner (S : Finset Sweep.Site → ℝ) (r R a : ℝ) (ha : 0 ≤ a) :
    Measurable (fun b => inner S r R b a) := by
  unfold inner
  exact measurable_clip (S := S) (r := r) (G := fun b θ => Quiet.Chord.mixed S r R b θ) ha
    (Quiet.Chord.measurable_mixed S measurable_const measurable_const measurable_fst measurable_snd)

private theorem measurable_single (S : Finset Sweep.Site → ℝ) (r a : ℝ) (ha : 0 ≤ a) :
    Measurable (fun b => single S r b a) := by
  unfold single
  have hpressure : Measurable (fun q : ℝ × ℝ =>
      TwoSided.pressure S (left r q.1) (-point r q.1 (rise r q.2))) :=
    TwoSided.measurable_pressure S (Shoulder.measurable_left measurable_const measurable_fst)
      (Shoulder.measurable_point measurable_const measurable_fst
        (Shoulder.measurable_rise measurable_const measurable_snd)).neg
  exact measurable_clip (S := S) (r := r)
    (G := fun b θ => TwoSided.pressure S (left r b) (-point r b (rise r θ))) ha hpressure

private theorem measurable_tail (S : Finset Sweep.Site → ℝ) (r R a : ℝ) (ha : 0 ≤ a) :
    Measurable (fun b => |inner S r R b a - single S r b a - r * Shoulder.force S r R b|) := by
  have hpair : Measurable (fun b : ℝ => ((r,R),b)) := measurable_const.prodMk measurable_id
  have hf : Measurable (fun b => Shoulder.force S r R b) := by
    have h := (Shoulder.measurable_force S).comp hpair
    simpa only [Function.comp_def] using h
  exact continuous_abs.measurable.comp
    (((measurable_inner S r R a ha).sub (measurable_single S r a ha)).sub (hf.const_mul r))

theorem payment (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (ha : a ∈ Ioc (0:ℝ) (exp x/64)) (htu : t ≤ u) :
    let S := entropy ν
    let f := fun z => |inner S (exp t) (exp u) (exp x*z) a -
      single S (exp t) (exp x*z) a - exp t * Shoulder.force S (exp t) (exp u) (exp x*z)|
    IntegrableOn f (Icc (1/32:ℝ) (1/16)) ∧
      (∫ z in Icc (1/32:ℝ) (1/16), f z) ≤ (1/tan (a/2)/p)*budget S p x t := by
  intro S f
  let J := Icc (1/32:ℝ) (1/16)
  let W := fun z => work S (exp x*z) t
  have hm : Measurable W :=
    (measurable_work hν).comp ((measurable_id.const_mul _).prodMk measurable_const)
  have hn (z : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) : 0 ≤ W z :=
    work_pos hν (time_aperture hx hz) t
  obtain ⟨hi,hW⟩ := ratio hp hm hn (Solo.work_integrable hν hp.1 hx t)
    (show (1:ℝ) ∈ Icc 1 2 by norm_num)
  simp only [one_mul] at hi hW
  change (∫ z in J, W z) ≤ motion S p x t/p at hW
  have hB : motion S p x t ≤ budget S p x t :=
    (le_add_of_nonneg_left (retained_nonneg hν p t)).trans
      ((le_add_of_nonneg_right (profile_order hν hp.1 hx t)).trans (action_le hν hp.1 hx t))
  have ht : 0 < tan (a/2) := Shoulder.Fillet.tan_half_pos
    ⟨ha.1,by linarith only [ha.2,hx]⟩
  have hk : 0 ≤ 1/tan (a/2) := (div_pos zero_lt_one ht).le
  obtain ⟨_,_,hc,_,hw⟩ := Prior.rectangle
  have hbalance := Radial.balance (Plane.box hν) (Plane.strip hν)
    (Probe.Straight.Side.exterior hν) hc hw
  have hle (z : ℝ) (hz : z ∈ J) : f z ≤ (1/tan (a/2))*W z := by
    have hsmall : z ∈ Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ) < 1/32).trans_le hz.1,
      hz.2.trans (by norm_num)⟩
    have hab : a ≤ exp x*z := calc
      _ ≤ exp x/64 := ha.2
      _ = exp x*(1/64) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hz.1]) (exp_pos x).le
    have hb := time_aperture hx hsmall
    have htail := inner_tail (Plane.strip hν) hbalance (exp_pos t) (exp_le_exp.mpr htu) ha.1 hab hb.2
    change f z ≤ (exp x*z/tan (a/2))*W z at htail
    exact htail.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hb.2.trans (by norm_num)) ht.le) (hn z hsmall))
  have hf : Measurable f :=
    (measurable_tail S (exp t) (exp u) a ha.1.le).comp (measurable_id.const_mul _)
  have hi' : IntegrableOn (fun z => (1/tan (a/2))*W z) J := hi.const_mul _
  have hj : IntegrableOn f J := by
    refine hi'.mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet J from measurableSet_Icc)] with z hz
    rw [Real.norm_of_nonneg (show 0 ≤ f z from abs_nonneg _)]
    exact hle z hz
  refine ⟨hj,?_⟩
  calc
    (∫ z in J, f z) ≤ ∫ z in J, (1/tan (a/2))*W z :=
      setIntegral_mono_on hj hi' measurableSet_Icc hle
    _ ≤ (1/tan (a/2))*(budget S p x t/p) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hW.trans (div_le_div_of_nonneg_right hB hp.1.le)) hk
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed
end
