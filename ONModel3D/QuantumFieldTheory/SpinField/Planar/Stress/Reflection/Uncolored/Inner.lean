module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Inner.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Erase
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Filling a hole on a successful bond table

The comparison retains the outer volume and the same observed bonds.
Their table may stop at the tested wall, since the unobserved part
beyond that wall can be reflected together with it.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm

open Construction Construction.WallGate StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

namespace Uncolored.Inner

variable {t b s n r : ℕ} {ω : BondState (window b s)} {C : ℝ} {F : Observable}

theorem continuous_bound (ht : 0 < t) (hb : 2*t ≤ b) (hr : 4*b < r) (hs : r < s)
    (hn : s ≤ n) (hC : 0 ≤ C) (hpin : ∀ o : ↥(box n),
      PinBound (induced betaChi o (window t n)) (region (box n) (window b n))
        (region (box n) (cubeWall (4*t+1))) C)
    (hω : ¬ Bad r s ω) (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ)
    (hx : DependsOn F (cubeWall s : Set Site)) :
    (∫ σ, F σ * kernel ω σ ∂(Report.freeLaw (window t n)).toMeasure) ≤
      C^2 * ∫ σ, F σ * kernel ω σ ∂(Report.freeLaw (box n)).toMeasure := by
  have hw := window_wall (by omega : 4*b < s)
  have ha := (window_mono b hn).trans (subset (by omega : t ≤ b) n)
  have hd : window t n ⊆ box n := Finset.sdiff_subset
  let o : ↥(box n) := ⟨0, origin_mem n⟩
  have hc : Continuous (fun σ => F σ * kernel ω σ) := hf.mul (continuous_kernel ω)
  have hg : DependsOn (fun σ => F σ * kernel ω σ) (window b s : Set Site) :=
    fun _ _ e => congrArg₂ (· * ·) ((hx.mono (Finset.coe_subset.mpr hw)) e) (kernel_support ω e)
  have hh := good o ht hb hr hs hn hC (hpin o) hω (continuous_sample hf)
    (fun _ => hp _) (sample_depends (hw.trans (ha.trans hd)) hx)
  rw [Report.freeLaw, Report.freeLaw,
    ← average_induced betaChi o hd hc (hg.mono (Finset.coe_subset.mpr ha)),
    ← average_induced betaChi o (Finset.Subset.refl _) hc
      (hg.mono (Finset.coe_subset.mpr (ha.trans hd)))]
  exact hh

theorem bounded_bound (ht : 0 < t) (hb : 2*t ≤ b) (hr : 4*b < r) (hs : r < s)
    (hn : s ≤ n) (hC : 0 ≤ C) (hpin : ∀ o : ↥(box n),
      PinBound (induced betaChi o (window t n)) (region (box n) (window b n))
        (region (box n) (cubeWall (4*t+1))) C)
    (hω : ¬ Bad r s ω) (hf : IsBoundedObservable F) (hp : ∀ σ, 0 ≤ F σ)
    (hx : DependsOn F (cubeWall s : Set Site)) :
    (∫ σ, F σ * kernel ω σ ∂(Report.freeLaw (window t n)).toMeasure) ≤
      C^2 * ∫ σ, F σ * kernel ω σ ∂(Report.freeLaw (box n)).toMeasure := by
  obtain ⟨R, g, hc, hloc, he, h₁, h₂⟩ :=
    approx (Report.freeLaw (window t n)) (Report.freeLaw (box n)) hf hx
  have hm (μ : ProbabilityMeasure (SpinConfiguration 2))
      (hμ : ∀ᵐ σ ∂μ.toMeasure, Tendsto (fun k => g k σ) atTop (𝓝 (F σ))) :
      Tendsto (fun k => ∫ σ, |g k σ| * kernel ω σ ∂μ.toMeasure) atTop
        (𝓝 (∫ σ, F σ * kernel ω σ ∂μ.toMeasure)) := by
    have hk := continuous_kernel ω
    refine tendsto_integral_of_dominated_convergence (fun σ => R * kernel ω σ)
      (fun k => ((hc k).abs.mul hk).aestronglyMeasurable)
      ((hk.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul R)
      (fun k => .of_forall fun σ => ?_) ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (kernel_nonneg ω σ))]
      exact mul_le_mul_of_nonneg_right (he k σ) (kernel_nonneg ω σ)
    · filter_upwards [hμ] with σ hi
      simpa only [abs_of_nonneg (hp σ)] using hi.abs.mul_const (kernel ω σ)
  refine le_of_tendsto_of_tendsto' (hm _ h₁) ((hm _ h₂).const_mul _) (fun k => ?_)
  exact continuous_bound ht hb hr hs hn hC hpin hω (hc k).abs
    (fun σ => abs_nonneg _) (fun _ _ e => congrArg abs (hloc k e))

end Uncolored.Inner

theorem innerUncoloredBound_of_radius (h : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ t b r s n : ℕ, 0 < t → 2*t ≤ b → 4*b < r → r < s → s ≤ n →
      ∀ ω : BondState (window b s), ¬ Bad r s ω →
      ∀ F : Observable, IsBoundedObservable F → DependsOn F (cubeWall s : Set Site) →
      (∀ σ, 0 ≤ F σ) →
      (∫ σ, F σ * kernel ω σ ∂(Report.freeLaw (window t n)).toMeasure) ≤
        C * ∫ σ, F σ * kernel ω σ ∂(Report.freeLaw (box n)).toMeasure := by
  obtain ⟨C, hC, hp⟩ := Uncolored.Inner.pin h
  refine ⟨C^2, by positivity, fun t b r s n ht hb hr hs hn ω hω F hf hx hpos => ?_⟩
  exact Uncolored.Inner.bounded_bound ht hb hr hs hn hC.le (hp t b n ht hb) hω hf hpos hx

theorem innerUncoloredBound (h : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ t s n : ℕ, 0 < t → 64*t < s → s ≤ n →
      ∀ ω : BondState (window (4*t) s), ¬ Bad (64*t) s ω →
      ∀ F : Observable, IsBoundedObservable F → DependsOn F (cubeWall s : Set Site) →
      (∀ σ, 0 ≤ F σ) →
      (∫ σ, F σ * kernel ω σ ∂(Report.freeLaw (window t n)).toMeasure) ≤
        C * ∫ σ, F σ * kernel ω σ ∂(Report.freeLaw (box n)).toMeasure := by
  obtain ⟨C, hC, hp⟩ := innerUncoloredBound_of_radius h
  exact ⟨C, hC, fun t s n ht hs hn => hp t (4*t) (64*t) s n ht (by omega) (by omega) hs hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm
end
