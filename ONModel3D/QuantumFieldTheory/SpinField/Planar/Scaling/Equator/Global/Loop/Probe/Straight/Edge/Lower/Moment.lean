module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Angle
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! The quarter moment of the angular profile is an average of hard cuts.
The logarithmic price of a cut is integrable in this parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M q t L A δ C v : ℝ} {n k : ℕ}

def moment (S : Finset Sweep.Site → ℝ) (t : ℝ) :=
  ∫ θ in Ioo 0 (π/2), min (θ ^ (1/4 : ℝ)) 1 * fullProfile S (exp t) θ

private def slice (S : Finset Sweep.Site → ℝ) (t x θ : ℝ) :=
  (Ioi (x^4)).indicator (fullProfile S (exp t)) θ

private theorem measurable_slice (hs : StripEntropy S M) :
    Measurable (fun p : (ℝ × ℝ) × ℝ => slice S p.1.2 p.1.1 p.2) := by
  have hm := (measurable_fullCharge_params hs
    (measurable_exp.comp (measurable_snd.comp (measurable_fst (β := ℝ))))
    (measurable_snd (α := ℝ × ℝ))).const_mul 2
  have he : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1.1 ^ 4 < p.2} :=
    measurableSet_lt ((measurable_fst.comp measurable_fst).pow_const 4) measurable_snd
  exact hm.indicator he

private theorem slice_integral (hs : StripEntropy S M) (hf : FlipInvariant S) (t x : ℝ) :
    (∫ θ in Ioo 0 (π/2), slice S t x θ) = slope S (x^4) t := by
  rw [Side.slope_profile hs hf (by positivity)]
  have he : Ioo (0:ℝ) (π/2) ∩ Ioi (x^4) = Ioo (x^4) (π/2) := by
    ext θ
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨(show 0 ≤ x^4 by positivity).trans_lt h.1,
      h.2⟩,h.1⟩⟩
  rw [← he, ← setIntegral_indicator measurableSet_Ioi]
  rfl

private theorem slice_measure (S : Finset Sweep.Site → ℝ) (t : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (∫ x in Ioo 0 1, slice S t x θ) = min (θ ^ (1/4 : ℝ)) 1 * fullProfile S (exp t) θ := by
  let a := min (θ ^ (1/4 : ℝ)) 1
  have ha : 0 ≤ a := by unfold a; positivity
  have he : Ioo (0:ℝ) 1 ∩ Iio (θ ^ (1/4 : ℝ)) = Ioo 0 a := by
    ext x
    simp only [mem_inter_iff,mem_Ioo,mem_Iio,a,lt_min_iff]
    tauto
  have hm : (∫ x in Ioo 0 1, (Iio (θ ^ (1/4 : ℝ))).indicator
      (fun _ => fullProfile S (exp t) θ) x) = a * fullProfile S (exp t) θ := by
    rw [setIntegral_indicator measurableSet_Iio,he,setIntegral_const,smul_eq_mul,
      Real.volume_real_Ioo,sub_zero,max_eq_left ha]
  refine Eq.trans ?_ hm
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hiff : θ ∈ Ioi (x^4) ↔ x ∈ Iio (θ ^ (1/4 : ℝ)) := by
    rw [mem_Ioi,mem_Iio,← rpow_lt_rpow_iff (pow_nonneg hx.1.le 4) hθ.le
      (by norm_num : 0 < (1/4:ℝ)),← rpow_natCast_mul hx.1.le]
    norm_num
  unfold slice
  by_cases h : θ ∈ Ioi (x^4)
  · rw [indicator_of_mem h,indicator_of_mem (hiff.mp h)]
  rw [indicator_of_notMem h,indicator_of_notMem (mt hiff.mpr h)]

theorem moment_eq (hs : StripEntropy S M) (hf : FlipInvariant S) (t : ℝ) :
    moment S t = ∫ x in Ioo 0 1, slope S (x^4) t := by
  have hi : IntegrableOn (fullProfile S (exp t)) (Ioo 0 (π/2)) := by
    simpa only [one_mul] using integrable_fullProfile hs.site unitMask (exp t)
  have hu : IntegrableOn (fun _ => (1:ℝ)) (Ioo (0:ℝ) 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hj : Integrable (Function.uncurry (slice S t)) ((volume.restrict (Ioo 0 1)).prod
      (volume.restrict (Ioo 0 (π/2)))) := by
    have hm := (measurable_slice hs).comp
      ((measurable_fst.prodMk (measurable_const (a := t))).prodMk measurable_snd)
    refine (hu.mul_prod hi).mono' hm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)]
      with p hθ
    obtain ⟨x,θ⟩ := p
    change θ ∈ Ioo 0 (π/2) at hθ
    have hp : 0 ≤ fullProfile S (exp t) θ := by
      apply le_trans _ (sub_nonneg.mp (profile_residual_nonneg hs (exp_pos _) le_rfl hθ))
      exact mul_nonneg zero_le_two (capCharge_nonneg hs.submod hs.site (exp_pos _) le_rfl
        ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩)
    simp only [Function.uncurry,slice,one_mul]
    by_cases h : θ ∈ Ioi (x^4)
    · rw [indicator_of_mem h,Real.norm_of_nonneg hp]
    rw [indicator_of_notMem h,norm_zero]
    exact hp
  rw [moment,← show (∫ x in Ioo 0 1, ∫ θ in Ioo 0 (π/2), slice S t x θ) =
    ∫ x in Ioo 0 1, slope S (x^4) t from integral_congr_ae (.of_forall (slice_integral hs hf t)),
    integral_integral_swap hj]
  exact setIntegral_congr_fun measurableSet_Ioo fun θ hθ => (slice_measure S t hθ.1).symm


theorem slope_pow_measurable (hs : StripEntropy S M) (hf : FlipInvariant S) :
    Measurable (fun p : ℝ × ℝ => slope S (p.1^4) p.2) := by
  simp_rw [← slice_integral hs hf]
  exact (measurable_slice hs).stronglyMeasurable.integral_prod_right'.measurable

theorem moment_measurable (hs : StripEntropy S M) (hf : FlipInvariant S) :
    Measurable (moment S) := by
  rw [show moment S = fun t => ∫ x in Ioo 0 1, slope S (x^4) t from
    funext (moment_eq hs hf)]
  exact (slope_pow_measurable hs hf).stronglyMeasurable.integral_prod_left'.measurable

theorem slope_pow_bound (hs : StripEntropy S M) (x t : ℝ) :
    slope S (x^4) t ∈ Icc 0 (exp t * contactRate S (exp t)) := by
  have ha : 0 ≤ x^4 := by positivity
  rw [slope_eq hs ha]
  exact ⟨(front_law hs ha t).slope_nonneg,(front_law hs ha t).slope_bound⟩

set_option maxHeartbeats 450000 in
theorem moment_bound (hs : StripEntropy S M) (hf : FlipInvariant S) (t : ℝ) :
    moment S t ∈ Icc 0 (exp t * contactRate S (exp t)) := by
  rw [moment_eq hs hf]
  refine ⟨setIntegral_nonneg measurableSet_Ioo (fun x _ => ?_),?_⟩
  · rw [slope_eq hs (by positivity)]
    exact (front_law hs (by positivity) _).slope_nonneg
  have hi : IntegrableOn (fun x => slope S (x^4) t) (Ioo 0 1) := by
    have hm' : Measurable (fun x : ℝ => slope S (x^4) t) :=
      Measurable.of_uncurry_right (f := fun x t => slope S (x^4) t) (slope_pow_measurable hs hf)
    refine Integrable.of_bound hm'.aestronglyMeasurable (exp t * contactRate S (exp t))
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (slope_pow_bound hs x t).1]
    exact (slope_pow_bound hs x t).2
  have hu : IntegrableOn (fun _ => exp t * contactRate S (exp t)) (Ioo (0:ℝ) 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hc := setIntegral_mono_on hi hu measurableSet_Ioo (fun x _ => (slope_pow_bound hs x t).2)
  simpa only [setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left zero_le_one,one_smul] using hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
