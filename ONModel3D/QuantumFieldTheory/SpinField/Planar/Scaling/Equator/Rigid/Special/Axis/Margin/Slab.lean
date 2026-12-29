module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Concentrate
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Normalize only the time coordinate and leave the spatial test fixed. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Filter Set MeasureTheory Critical
open Critical.Rotation (Plane)
open scoped ContDiff Topology

def slabTime (n : ℕ) : ℝ → ℝ := timeWindow n

theorem slabTime_nonneg (n : ℕ) (s : ℝ) : 0 ≤ slabTime n s := (timeBump n).nonneg_normed s

theorem slabTime_mass (n : ℕ) : (∫ s, slabTime n s) = 1 := (timeBump n).integral_normed

theorem slabTime_shrinks (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, tsupport (slabTime n) ⊆ Metric.ball 0 ε :=
  timeWindow_shrinks ε hε

theorem slabTime_transform_tendsto (x : ℝ) :
    Tendsto (fun n => Poisson.transform (slabTime n) x) atTop (𝓝 1) :=
  timeWindow_tendsto x

@[expose] def slab (n : ℕ) (ψ : Plane → ℝ) (p : Turn.Event) : ℝ := slabTime n p.1 * ψ p.2

theorem slab_smooth (n : ℕ) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (slab n ψ) :=
  ((timeBump n).contDiff_normed.comp contDiff_fst).mul (hψ.comp contDiff_snd)

theorem slab_support (n : ℕ) (ψ : Plane → ℝ) :
    tsupport (slab n ψ) ⊆ tsupport (slabTime n) ×ˢ tsupport ψ := by
  refine closure_minimal ?_ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro p hp
  change slabTime n p.1 * ψ p.2 ≠ 0 at hp
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩

theorem slab_compact (n : ℕ) {ψ : Plane → ℝ} (hψ : HasCompactSupport ψ) :
    HasCompactSupport (slab n ψ) :=
  ((timeBump n).hasCompactSupport_normed.prod hψ).of_isClosed_subset
    (isClosed_tsupport _) (slab_support n ψ)

@[expose] def slabTest (n : ℕ) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : RealTest :=
  Reading.test (slab_smooth n hψ) (slab_compact n hc)

theorem slabTest_compact (n : ℕ) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : HasCompactSupport ⇑(slabTest n hψ hc) :=
  (slab_compact n hc).comp_homeomorph Reading.event.toHomeomorph

theorem slabTest_support {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, tsupport ⇑(slabTest n hψ hc) ⊆
      Reading.event ⁻¹' (Metric.ball 0 ε ×ˢ tsupport ψ) := by
  filter_upwards [slabTime_shrinks ε hε] with n hn
  have hs : tsupport (slab n ψ) ⊆ Metric.ball 0 ε ×ˢ tsupport ψ := by
    intro p hp
    obtain ⟨ht,hy⟩ := slab_support n ψ hp
    exact ⟨hn ht,hy⟩
  exact (Reading.test_inside (slab_smooth n hψ) (slab_compact n hc) hs).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
