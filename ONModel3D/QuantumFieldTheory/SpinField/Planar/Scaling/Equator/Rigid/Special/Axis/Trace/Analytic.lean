module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Damping
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Ring

/-! A positive heat-time matrix element determines all its boundary
values in real time on the same Hilbert space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Filter Set MeasureTheory Complex Margin
open Critical.Rotation (EnergyPoint)
open scoped Topology

theorem heat_unique {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z | 0 < z.im}) (hG : DifferentiableOn ℂ G {z | 0 < z.im})
    (hc : ContinuousOn F {z | 0 ≤ z.im}) (hd : ContinuousOn G {z | 0 ≤ z.im})
    (h : ∀ s > (0:ℝ), F (s * I) = G (s * I)) (t : ℝ) : F t = G t := by
  let A : Set ℂ := {z | 0 < z.im}
  have ho : IsOpen A := isOpen_lt continuous_const continuous_im
  have he : EqOn F G A := by
    refine (hF.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
      (hG.analyticOnNhd ho) (convex_halfSpace_im_gt 0).isPreconnected
      (z₀ := I) (by change 0 < I.im; simp) ?_
    have ht : Tendsto (fun s : ℝ => (s:ℂ) * I) (𝓝[>] 1) (𝓝 I) := by
      simpa only [ofReal_one,one_mul] using
        (continuous_ofReal.mul_const I).continuousWithinAt (x := 1) (s := Ioi 1) |>.tendsto
    have hn : Tendsto (fun s : ℝ => (s:ℂ) * I) (𝓝[>] 1) (𝓝[≠] I) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      change (s:ℂ)*I ≠ I
      intro e
      have hh := congrArg Complex.im e
      exact (show 1 < s from hs).ne' (by simpa using hh)
    intro hu
    obtain ⟨s,hs,hne⟩ := ((hn.eventually hu).and self_mem_nhdsWithin).exists
    exact hs (h s (zero_lt_one.trans hne))
  let p := fun r : ℝ => (t : ℂ) + r * I
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), p r ∈ A := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < (p r).im
    simpa [p] using (show 0 < r from hr)
  have hlim : Tendsto p (𝓝[>] (0:ℝ)) (𝓝[{z : ℂ | 0 ≤ z.im}] (t:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hpos.mono fun r hr => (show 0 < (p r).im from hr).le⟩
    simpa only [p,ofReal_zero,zero_mul,add_zero] using
      (show Continuous p by unfold p; fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hc _ (show 0 ≤ (t:ℂ).im from le_rfl)).tendsto.comp hlim)
    ((hd _ (show 0 ≤ (t:ℂ).im from le_rfl)).tendsto.comp hlim)
    (hpos.mono fun _ h' => he h')

theorem spectrum_time {σ : Measure EnergyPoint} {g : EnergyPoint → ℂ} {F : ℂ → ℂ}
    (hn : ∀ᵐ z ∂σ, 0 ≤ z.1) (hg : Integrable g σ)
    (hd : DifferentiableOn ℂ F {z | 0 < z.im}) (hc : ContinuousOn F {z | 0 ≤ z.im})
    (hh : ∀ s > (0:ℝ), F (s * I) = ∫ z, (Reading.heat s z : ℂ) * g z ∂σ) (t : ℝ) :
    F t = ∫ z, g z * Boost.wave (t * z.1) ∂σ := by
  rw [← positive_real σ g Prod.fst t]
  refine heat_unique hd (positive_differentiableOn hg continuous_fst hn)
    hc (positive_continuousOn hg continuous_fst hn) ?_ t
  intro s hs
  rw [hh s hs,positive]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only [Reading.heat]
  rw [ofReal_exp,ofReal_neg,ofReal_mul,mul_comm (g z),
    ← mul_assoc,← mul_assoc,mul_comm I (s:ℂ),mul_assoc (s:ℂ) I I,I_mul_I,mul_neg_one,neg_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
