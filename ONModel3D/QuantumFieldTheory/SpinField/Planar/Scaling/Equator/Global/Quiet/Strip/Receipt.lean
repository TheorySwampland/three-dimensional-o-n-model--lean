module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Receipt.Angle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A common sampled error for the two fixed shoulders, independent of the time cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Real Loop.Probe.Tip.Chart
open UniqueCFT.Entropy.Sweep.ArcLoop
open Loop.Probe

open UniqueCFT.Geometry (Observed angleWidth)
open Loop.Time.Fixed (clip)

variable {S : Finset Sweep.Site → ℝ} {M a : ℝ} {ρ : ProbabilityMeasure ℝ}

private theorem clip_observed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : Ω → ℝ} {f : Ω → ℝ → ℝ} (hs : StripEntropy S M) (hr : Observed μ r)
    (ha : 0 ≤ a) (hf : Measurable (Function.uncurry f)) (hb : ∀ x y, |f x y| ≤ M) :
    Observed μ (fun x => clip S (r x) a (f x)) := by
  have h : Observed μ (fun x => ∫ θ in (0:ℝ)..a, sin θ * (rootMean S (r x) - f x θ)) := by
    apply observed_interval (g := fun x θ => sin θ * (rootMean S (r x) - f x θ)) ha
    have hm : Measurable (fun z : Ω × ℝ => rootMean S (r z.1)) :=
      ((rootMean_antitone hs.submod hs.site).measurable.comp hr.measurable).comp
        measurable_fst
    refine ⟨(measurable_sin.comp measurable_snd).mul (hm.sub hf),M+M,?_⟩
    filter_upwards with x
    rw [Function.uncurry,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans
      ((abs_sub ..).trans (add_le_add (rootMean_abs_le hs.site _) (hb ..)))
  simpa only [clip,sq] using (hr.mul hr).mul h

private theorem observed_shoulders (hs : StripEntropy S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (ha : 0 ≤ a) (b T s : ℝ) :
    Observed (product ρ T) (fun z => shoulders S b a (Loop.Probe.inner s z) (scale s z)) := by
  have hr := observed_scale ρ T s
  have hR := observed_inner hρ T s
  have hk : Observed (product ρ T) (fun z => (Loop.Probe.inner s z+scale s z)/scale s z) := by
    refine ⟨(hR.measurable.add hr.measurable).div hr.measurable,3,?_⟩
    filter_upwards [supports hρ T] with z hz
    have he : 0 < scale s z := exp_pos _
    rw [Loop.Probe.inner,← add_one_mul,mul_div_cancel_right₀ _ he.ne']
    exact abs_le.mpr ⟨by linarith only [hz.2.1],by linarith only [hz.2.2]⟩
  have hl := clip_observed (f := fun z => mixed S (scale s z) (Loop.Probe.inner s z) b)
    hs hr ha (measurable_mixed S (hr.measurable.comp measurable_fst)
      (hR.measurable.comp measurable_fst) measurable_const measurable_snd)
    (fun _ _ => TwoSided.pressure_bound hs.site ..)
  have hu := clip_observed (f := fun z => same S (scale s z) (Loop.Probe.inner s z+2*scale s z) b)
    hs hr ha (measurable_same S (hr.measurable.comp measurable_fst)
      ((hR.measurable.add (hr.measurable.const_mul 2)).comp measurable_fst)
      measurable_const measurable_snd) (fun _ _ => TwoSided.pressure_bound hs.site ..)
  exact ((Observed.const _ (2*π)).mul hk).mul (hl.add hu)

theorem observed_bill (hs : StripEntropy S M) (ρ : ProbabilityMeasure ℝ)
    (j : End) (u b a T s : ℝ) :
    Observed (product ρ T) (fun z => scale s z ^2 * bill S j u b a z.2 (scale s z)) := by
  have hr := observed_scale ρ T s
  obtain ⟨C,hc⟩ := bill_bound hs j u b a
  have hb : Observed (product ρ T) (fun z => bill S j u b a z.2 (scale s z)) := by
    refine ⟨?_,C,.of_forall fun z => ?_⟩
    · simpa only [Function.comp_def,Function.uncurry] using
        (bill_measurable S j u b a).comp (measurable_snd.prodMk hr.measurable)
    exact (abs_of_nonneg (hc z.2 (scale s z)).1).trans_le (hc z.2 (scale s z)).2
  simpa only [sq] using (hr.mul hr).mul hb

theorem receipt (hs : StripEntropy S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2)
    (ha : a ∈ Icc 0 (π/2)) (u b T s : ℝ) (n : ℕ) :
    |test ρ T n s (pointRim S u a) - test ρ T n s (shoulders S b a)| ≤
      6*π*a*((∫ z, scale s z ^2 * bill S .inner u b a z.2 (scale s z) ∂product ρ T)+
        (∫ z, scale s z ^2 * bill S .outer u b a z.2 (scale s z) ∂product ρ T)) := by
  have hr := observed_scale ρ T s
  have hd := (observed_inner hρ T s).add hr
  have hu : Observed (product ρ T) (fun z => pointRim S u a (Loop.Probe.inner s z) (scale s z)) :=
    ((Observed.const _ 16).mul (hd.mul hr)).mul ((Observed.const _ angleWidth).mul
      (rim_observed hs hd.measurable hr.measurable measurable_const ha.2))
  have hv := observed_shoulders hs hρ ha.1 b T s
  have hl := (observed_bill hs ρ .inner u b a T s).integrable
  have hg := (observed_bill hs ρ .outer u b a T s).integrable
  rw [test,test,← mean_sub hu hv,mean,← Real.norm_eq_abs,← integral_add hl hg,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hl.add hg).const_mul _) ?_
  filter_upwards [supports hρ T] with z hz
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Potential.cutoff_range T n z.1).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Potential.cutoff_range T n z.1).2).trans
    (angles hs (exp_pos _) hz.2 ha u b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
