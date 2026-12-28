module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.History

/-! Integrate the ordered sum over the original common orientation
and displacement. The right side is a conditional information for
one fixed shell and one fixed exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)
open UniqueCFT.Entropy.Sweep.Inner
open Arm.Slot (charge)

variable {L s t M : ℝ} {z : ℂ} {P : Set ℂ} {S : Finset Sweep.Site → ℝ}

theorem moving_sites {Ω : Type*} [MeasurableSpace Ω]
    {ω : Ω → Circle × ℂ} {r : Ω → ℝ} (hω : Measurable ω) (hr : Measurable r) (L : ℝ) :
    Measurable (fun x => sites (ω x) (tube' (r x) L)) := by
  apply measurable_finset_iff.mpr
  intro i
  have hp : Measurable (fun x => position (ω x) i + (r x:ℂ)*Complex.I) :=
    ((measurable_position i).comp hω).add ((Complex.continuous_ofReal.measurable.comp hr).mul_const _)
  have hx := Complex.measurable_re.comp hp
  have hy := Complex.measurable_im.comp hp
  have hc : Measurable (fun x => chord (r x) (position (ω x) i + (r x:ℂ)*Complex.I).im) :=
    Real.continuous_sqrt.measurable.comp ((hr.pow_const 2).sub (hy.pow_const 2))
  simp only [mem_sites (window_tube' ..).bounded]
  simp only [tube',mem_ofPred_eq,mem_tube,zero_add]
  apply measurableSet_setOfPred.mp
  exact (measurableSet_lt (continuous_abs.measurable.comp hy) hr).inter
    ((measurableSet_lt (measurable_const.sub hc) hx).inter (measurableSet_lt hx hc))

theorem score_measurable (S : Finset Sweep.Site → ℝ) (hp : Sweep.Window P) (L : ℝ) :
    Measurable (Function.uncurry (score S P L)) :=
  measurable_siteGain S ((measurable_sites hp).comp measurable_rootSample)
    (moving_sites measurable_rootSample ((time_measurable L).comp measurable_snd) L) 0

theorem score_bound (hm : SiteBound S M) (P : Set ℂ) (L : ℝ) (a : Circle) (z : ℂ) :
    |score S P L a z| ≤ 2*M := siteGain_abs hm ..

def gain (S : Finset Sweep.Site → ℝ) (P : Set ℂ) (L : ℝ) (z : ℂ) :=
  ∫ a, score S P L a z ∂orientation

theorem gain_measurable (S : Finset Sweep.Site → ℝ) (hp : Sweep.Window P) (L : ℝ) :
    Measurable (gain S P L) :=
  (score_measurable S hp L).stronglyMeasurable.integral_prod_left.measurable

theorem gain_bound (hm : SiteBound S M) (P : Set ℂ) (L : ℝ) (z : ℂ) :
    |gain S P L z| ≤ 2*M := by
  rw [gain,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (2*M)) ?_).trans_eq (by simp)
  exact .of_forall fun _ => by rw [Real.norm_eq_abs]; exact score_bound hm ..

theorem gain_nonneg (h : Submodular S) (hp : Sweep.Window P) (L : ℝ) (hz : z ∉ P) :
    0 ≤ gain S P L z :=
  integral_nonneg fun _ => siteGain_nonneg h (root_notMem hp hz _)

theorem integrated (hs : StripEntropy S M) (hL : 0 ≤ L) (ha : 0 < s) (hp : Sweep.Window P)
    (hd : Disjoint (tube' t L) P) :
    (∫ z in face s t, gain S P L z) ≤ charge S P (tube' s L) (tube' t L \ tube' s L) := by
  have hw := window_face ha t
  have hi := integrable_scoreSum (score_measurable S hp L) (score_bound hs.site P L) hw
  have hb := window_tube' s L
  have hc := (window_tube' t L).sdiff hb
  have hh := (((integrable_sites S (hp.union hb)).add
    (integrable_sites S (hb.union hc))).sub (integrable_sites S hb)).sub
      (integrable_sites S ((hp.union hb).union hc))
  have hg : Integrable (fun ω => cmi S (sites ω P) (sites ω (tube' s L))
      (sites ω (tube' t L \ tube' s L))) Sweep.law := by
    simpa only [Pi.add_def,Pi.sub_def,cmi,sites_union (hp.union hb).bounded hc.bounded,
      sites_union hp.bounded hb.bounded,sites_union hb.bounded hc.bounded] using hh
  unfold gain
  rw [← integral_scoreSum (score_measurable S hp L) (score_bound hs.site P L) hw]
  refine integral_mono_ae hi hg ?_
  filter_upwards [solo hL ha t] with ω hω
  refine le_trans (le_of_eq ?_) (sum hs.submod hL ha hp hd hω)
  exact Finset.sum_congr rfl fun i _ => at_position hs.translate hp L ω i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front
end
