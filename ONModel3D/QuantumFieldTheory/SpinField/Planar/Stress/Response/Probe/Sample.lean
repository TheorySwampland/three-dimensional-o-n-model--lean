module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Moment

/-! Finite sampling of the translated external probe. On a compact set of
probe positions a common finite set of spin sites suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Metric


variable {g f : RealTest} {K : Set (Point 2)}

theorem exists_sites (b : Spacing) (hg : HasCompactSupport ⇑g) (hK : IsCompact K) :
    ∃ s : Finset Site, ∀ a ∉ s, ∀ y ∈ K, g (position b a - y) = 0 := by
  classical
  let L := (fun p : Point 2 × Point 2 => p.1 + p.2) '' (tsupport ⇑g ×ˢ K)
  have hl : IsCompact L := (hg.isCompact.prod hK).image (by fun_prop)
  let φ := L.indicator (fun _ => (1:ℝ))
  have hc : HasCompactSupport φ := .of_support_subset_isCompact hl Set.support_indicator_subset
  refine ⟨(finite_position_support b hc).toFinset, ?_⟩
  intro a ha y hy
  by_contra hn
  have hmem : position b a ∈ L :=
    ⟨(position b a - y, y), ⟨subset_tsupport _ hn, hy⟩, sub_add_cancel ..⟩
  exact ha ((finite_position_support b hc).mem_toFinset.mpr
    (by change φ (position b a) ≠ 0; rw [show φ (position b a) = 1 from Set.indicator_of_mem hmem _]; norm_num))

def sample (z : Spacing → Spacing) (b : Spacing) (g : RealTest)
    (y : Point 2) : Observable :=
  fun σ => ∑' a : Site, b.val ^ 3 * (g (position b a - y) * ((z b).val * (σ a).val 0))

theorem sample_eq (z : Spacing → Spacing) (b : Spacing) (s : Finset Site)
    (y : Point 2) (hs : ∀ a ∉ s, g (position b a - y) = 0) (σ : SpinConfiguration 2) :
    sample z b g y σ = ∑ a ∈ s, b.val ^ 3 * (g (position b a - y) * ((z b).val * (σ a).val 0)) :=
  tsum_eq_sum fun a ha => by rw [hs a ha, zero_mul, mul_zero]

theorem sample_smooth (z : Spacing → Spacing) (b : Spacing) (hg : HasCompactSupport ⇑g)
    (σ : SpinConfiguration 2) : ContDiff ℝ ∞ (fun y => sample z b g y σ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨s, hs⟩ := exists_sites b hg (isCompact_closedBall y 1)
  have he : (fun x => sample z b g x σ) =ᶠ[𝓝 y] fun x =>
      ∑ a ∈ s, b.val ^ 3 * (g (position b a - x) * ((z b).val * (σ a).val 0)) := by
    filter_upwards [closedBall_mem_nhds y one_pos] with x hx
    exact sample_eq z b s x (fun a ha => hs a ha x hx) σ
  apply ContDiffAt.congr_of_eventuallyEq _ he
  exact (ContDiff.sum fun a _ => contDiff_const.mul
    (((g.smooth _).comp (show ContDiff ℝ ∞ (fun x => position b a - x) by fun_prop)).mul
      contDiff_const)).contDiffAt

theorem sample_continuous (z : Spacing → Spacing) (b : Spacing) (hg : HasCompactSupport ⇑g) :
    Continuous (sample z b g).uncurry := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨s, hs⟩ := exists_sites b hg (isCompact_closedBall p.1 1)
  have he : (sample z b g).uncurry =ᶠ[𝓝 p] fun q =>
      ∑ a ∈ s, b.val ^ 3 * (g (position b a - q.1) * ((z b).val * (q.2 a).val 0)) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds p.1 one_pos)] with q hq
    exact sample_eq z b s q.1 (fun a ha => hs a ha q.1 hq) q.2
  apply ContinuousAt.congr_of_eventuallyEq _ he
  apply Continuous.continuousAt
  refine continuous_finsetSum _ fun a _ => continuous_const.mul
    ((g.continuous.comp (show Continuous
      (fun q : Point 2 × SpinConfiguration 2 => position b a - q.1) by fun_prop)).mul (continuous_const.mul ?_))
  fun_prop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
