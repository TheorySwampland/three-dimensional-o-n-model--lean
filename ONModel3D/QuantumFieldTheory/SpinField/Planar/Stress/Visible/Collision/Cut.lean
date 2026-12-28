module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Test

/-! A radial cutoff whose derivative stays strictly inside the open
annulus used to pair two stress insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace Collision

open Multiple.Expansion.Window.Table (ringRegion)

private theorem partial_off (g : RealTest) {x : Point 2} {c : ℝ}
    (he : ⇑g =ᶠ[𝓝 x] (fun _ => c)) (i : Fin 3) :
    x ∉ tsupport ⇑(wardPartial ℝ i g) := by
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_
  filter_upwards [he.eventuallyEq_nhds] with y hy
  rw [wardPartial_apply, hy.fderiv_eq]
  simp

theorem exists_cut :
    ∃ g : RealTest, HasCompactSupport ⇑g ∧
      (∀ a, tsupport ⇑(wardPartial ℝ a g) ⊆ ringRegion) ∧
      (∀ x, radius x < 1/8 → g x = 1) ∧ (∀ x, 1/4 < radius x → g x = 0) := by
  let f := fun x : Point 2 => 1 - Real.smoothTransition (100 * radius x ^ 2 - 3)
  have hs : ContDiff ℝ ∞ (fun x : Point 2 => radius x ^ 2) := by
    simp only [Geometry.radius_sq, dotProduct]
    fun_prop
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul hs).sub contDiff_const))
  have hn (x : Point 2) (hx : radius x ≤ 3/20) : f x = 1 := by
    have h : 0 ≤ radius x := Real.sqrt_nonneg _
    have hu : 100 * radius x ^ 2 - 3 ≤ 0 := by
      linarith [pow_le_pow_left₀ h hx 2]
    rw [show f x = 1 - Real.smoothTransition (100 * radius x ^ 2 - 3) by rfl,
      Real.smoothTransition.zero_of_nonpos hu, sub_zero]
  have ho (x : Point 2) (hx : 1/5 ≤ radius x) : f x = 0 := by
    have hu : 1 ≤ 100 * radius x ^ 2 - 3 := by
      linarith [pow_le_pow_left₀ (show (0:ℝ) ≤ 1/5 by norm_num) hx 2]
    rw [show f x = 1 - Real.smoothTransition (100 * radius x ^ 2 - 3) by rfl,
      Real.smoothTransition.one_of_one_le hu, sub_self]
  have hc : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Point 2) (1/5)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Scaling.Collision.norm_le_radius _).trans
      (le_of_not_ge (fun h => hx (ho x h)))
  let g : RealTest := hc.toSchwartzMap hf
  refine ⟨g, hc, ?_, fun x hx => hn x (by linarith), fun x hx => ho x (by linarith)⟩
  intro a x hx
  constructor
  · by_contra! h
    have he : ⇑g =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [(Geometry.continuous_radius.tendsto x).eventually_lt_const
        (show radius x < 3/20 by linarith)] with y hy
      exact hn y hy.le
    exact partial_off g he a hx
  by_contra! h
  have he : ⇑g =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(Geometry.continuous_radius.tendsto x).eventually_const_lt
      (show 1/5 < radius x by linarith)] with y hy
    exact ho y hy.le
  exact partial_off g he a hx

end Collision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
