module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Approximation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The good-table comparison in a punctured free volume

Fixing a bond table where either coordinate has at most one crossing
cluster permits recovery of an arbitrary bounded observation on the
inner wall. The cost is uniform in the outer volume. The same test and
the same table occur on both sides of the comparison.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm

open Construction Construction.WallGate StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

namespace Uncolored

variable {t s L n : ℕ} {ω : BondState (window t L)} {C : ℝ} {F : Observable}

theorem continuous_comparison (hs : 4*t < s) (hL : s ≤ L) (hn : 4*L ≤ n) (hC : 0 ≤ C)
    (hpin : ∀ o : ↥(window t n),
      PinBound (induced betaChi o (window t (4*L))) (region (window t n) (window t L))
        (region (window t n) (cubeWall (4*L))) C)
    (hω : ¬ Bad s L ω) (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ)
    (hx : DependsOn F (cubeWall s : Set Site)) :
    (∫ σ, F σ * kernel ω σ ∂(punctured t (4*L)).toMeasure) ≤
      C^2 * ∫ σ, F σ * kernel ω σ ∂(punctured t n).toMeasure := by
  have hw := window_wall (by omega : 4*t < L)
  have hi := (window_wall hs).trans (window_mono t hL)
  have ha := window_mono t (by omega : L ≤ 4*L)
  have hd := window_mono t hn
  have hne := Angle.wall_nonempty (by omega : 1 ≤ L)
  obtain ⟨z, hz⟩ := hne
  let o : ↥(window t n) := ⟨z, hd (ha (hw hz))⟩
  have hc : Continuous (fun σ => F σ * kernel ω σ) := hf.mul (continuous_kernel ω)
  have hg : DependsOn (fun σ => F σ * kernel ω σ) (window t L : Set Site) :=
    fun _ _ e => congrArg₂ (· * ·) ((hx.mono (Finset.coe_subset.mpr hi)) e) (kernel_support ω e)
  have ht := good_average o hw hi ⟨z, hz⟩ ha hd (window_boundary (by omega) hn o)
    (collar_separates (by omega) hn o) hC (hpin o) hω (continuous_sample hf)
    (fun _ => hp _) (sample_depends (hi.trans (ha.trans hd)) hx)
  change (∫ σ, F σ * kernel ω σ ∂(volumeLaw betaChi (window t (4*L)) 0 (exterior 0)).toMeasure) ≤
    C^2 * ∫ σ, F σ * kernel ω σ ∂(volumeLaw betaChi (window t n) 0 (exterior 0)).toMeasure
  rw [← average_induced betaChi o hd hc (hg.mono (Finset.coe_subset.mpr ha)),
    ← average_induced betaChi o (Finset.Subset.refl _) hc
      (hg.mono (Finset.coe_subset.mpr (ha.trans hd)))]
  exact ht

theorem bounded_comparison (hs : 4*t < s) (hL : s ≤ L) (hn : 4*L ≤ n) (hC : 0 ≤ C)
    (hpin : ∀ o : ↥(window t n),
      PinBound (induced betaChi o (window t (4*L))) (region (window t n) (window t L))
        (region (window t n) (cubeWall (4*L))) C)
    (hω : ¬ Bad s L ω) (hf : IsBoundedObservable F) (hp : ∀ σ, 0 ≤ F σ)
    (hx : DependsOn F (cubeWall s : Set Site)) :
    (∫ σ, F σ * kernel ω σ ∂(punctured t (4*L)).toMeasure) ≤
      C^2 * ∫ σ, F σ * kernel ω σ ∂(punctured t n).toMeasure := by
  obtain ⟨R, g, hc, hloc, hb, h₁, h₂⟩ := approx (punctured t (4*L)) (punctured t n) hf hx
  have ht (μ : ProbabilityMeasure (SpinConfiguration 2))
      (hm : ∀ᵐ σ ∂μ.toMeasure, Tendsto (fun k => g k σ) atTop (𝓝 (F σ))) :
      Tendsto (fun k => ∫ σ, |g k σ| * kernel ω σ ∂μ.toMeasure) atTop
        (𝓝 (∫ σ, F σ * kernel ω σ ∂μ.toMeasure)) := by
    have hK := continuous_kernel ω
    refine tendsto_integral_of_dominated_convergence (fun σ => R * kernel ω σ)
      (fun k => ((hc k).abs.mul hK).aestronglyMeasurable)
      ((hK.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul R)
      (fun k => .of_forall fun σ => ?_) ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (kernel_nonneg ω σ))]
      exact mul_le_mul_of_nonneg_right (hb k σ) (kernel_nonneg ω σ)
    · filter_upwards [hm] with σ he
      simpa only [abs_of_nonneg (hp σ)] using he.abs.mul_const (kernel ω σ)
  refine le_of_tendsto_of_tendsto' (ht _ h₁) ((ht _ h₂).const_mul _) (fun k => ?_)
  exact continuous_comparison hs hL hn hC hpin hω (hc k).abs
    (fun σ => abs_nonneg _) (fun _ _ e => congrArg abs (hloc k e))

end Uncolored

/-- Uniformly over all successful records, the far exterior can be
restored at a fixed multiplicative cost. -/
theorem uncoloredBound (h : Current.BoundedTwist) : UncoloredBound := by
  obtain ⟨C, hC, hp⟩ := collar_pin h
  refine ⟨C^2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with t ht L hL
  filter_upwards [eventually_ge_atTop (4*L)] with n hn ω hω F hf hx hpos
  exact Uncolored.bounded_comparison (by omega) (by omega) hn hC.le
    (hp t L n (by omega) hn) hω hf hpos hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm
end
