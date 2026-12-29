module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Bound.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Letter
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Bound.Translate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Average
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Slab
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Concentrate
import Mathlib.Analysis.Convolution

/-! After heat is split off from each gap, a time bump can be
removed independently of the spatial scale and the clipping height. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Filter MeasureTheory Complex Set Margin
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E}

theorem slab_smooth_time (m : ℕ) : ContDiff ℝ ∞ (slabTime m) :=
  (timeBump m).contDiff_normed

theorem slab_compact_time (m : ℕ) : HasCompactSupport (slabTime m) :=
  (timeBump m).hasCompactSupport_normed

theorem Clock.damp_average (h : Clock C Ω) {χ : ℝ → ℝ}
    (hc : Continuous χ) (hk : HasCompactSupport χ) (B : E →L[ℂ] E) {s : ℝ} (hs : 0 < s) :
    damp C s (average h hc hk B) = average h hc hk (damp C s B) := by
  let R := C ((s:ℂ)*I)
  have hi : 0 ≤ ((s:ℂ)*I).im := by simpa using hs.le
  apply ContinuousLinearMap.ext
  intro x
  change R (average h hc hk B (R x)) = _
  rw [average_apply,average_apply,← R.integral_comp_comm (average_integrable h hc hk B (R x))]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [show ∀ v, R (χ t • v) = χ t • R v from fun v => (R.restrictScalars ℝ).map_smul _ v]
  exact congrArg (χ t • ·) (DFunLike.congr_fun (h.sandwich_real hi hi t B) x)

omit [CompleteSpace E] in
theorem moving_apply {ι : Type*} {l : Filter ι} {B : ι → E →L[ℂ] E} {D : E →L[ℂ] E}
    {x : ι → E} {y : E} (hb : Tendsto B l (𝓝 D)) (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun n => B n (x n)) l (𝓝 (D y)) :=
  (show Continuous (fun p : (E →L[ℂ] E) × E => p.1 p.2) by fun_prop).continuousAt.tendsto.comp
    (hb.prodMk_nhds hx)

theorem Clock.moving_average (h : Clock C Ω) {B : ℕ → E →L[ℂ] E} {D : E →L[ℂ] E}
    {x : ℕ → E} {y : E} (hb : Tendsto B atTop (𝓝 D)) (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => average h (slab_smooth_time n).continuous (slab_compact_time n) (B n) (x n))
      atTop (𝓝 (D y)) := by
  let f := fun n (t : ℝ) => (averageFamily h (B n)).op (-t) (x n)
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 (0:ℝ)
  have hn : Tendsto (Prod.fst : ℕ × ℝ → ℕ) l atTop := tendsto_fst
  have ht : Tendsto (Prod.snd : ℕ × ℝ → ℝ) l (𝓝 0) := tendsto_snd
  have hz : Tendsto (fun p : ℕ × ℝ => -p.2) l (𝓝 0) := by simpa only [neg_zero] using ht.neg
  have h₁ : Tendsto (fun p : ℕ × ℝ => C p.2 (x p.1)) l (𝓝 y) := by
    simpa only [Function.comp_def,ofReal_zero,h.zero,one_apply_eq_self] using
      (h.real_joint.tendsto (0,y)).comp (ht.prodMk_nhds (hx.comp hn))
  have h₂ : Tendsto (Function.uncurry f) l (𝓝 (D y)) := by
    have h₀ := (h.real_joint.tendsto (0,D y)).comp
      (hz.prodMk_nhds (moving_apply (hb.comp hn) h₁))
    simpa only [Function.comp_def,Function.uncurry,f,averageFamily,mul_apply_eq_comp,
      ofReal_zero,h.zero,one_apply_eq_self,ofReal_neg,neg_neg] using! h₀
  have hs : Tendsto (fun n => Function.support (slabTime n)) atTop (𝓝 (0:ℝ)).smallSets := by
    apply tendsto_smallSets_iff.mpr
    intro U hU
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hU
    filter_upwards [slabTime_shrinks r hr] with n hn'
    exact ((subset_tsupport _).trans hn').trans hb
  have hm (n) : AEStronglyMeasurable (f n) volume :=
    (((averageFamily h (B n)).continuous (x n)).comp continuous_neg).aestronglyMeasurable
  have hlim := MeasureTheory.convolution_tendsto_right (μ := (volume : Measure ℝ))
    (φ := slabTime) (g := f) (k := fun _ => (0:ℝ)) (.of_forall slabTime_nonneg)
    (.of_forall slabTime_mass) hs (.of_forall hm) h₂ tendsto_const_nhds
  simpa only [convolution_def,ContinuousLinearMap.lsmul_apply,zero_sub,neg_neg,
    f,averageFamily,average_apply] using hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
