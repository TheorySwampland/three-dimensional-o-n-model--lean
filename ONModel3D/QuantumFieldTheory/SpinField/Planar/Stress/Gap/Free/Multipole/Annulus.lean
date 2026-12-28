module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Shell
import Mathlib.Tactic.Ring

/-!
# Two smooth cutoffs around an isolated point

The ambient function is only required to be twice differentiable off
the origin in the indicated neighborhood. Every application of the
Newton formula will be to a compactly supported smooth function.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Multipole

open MeasureTheory Metric
open StatisticalMechanics.PhaseDiagram.Decay
open OrderedPhase.Newton (laplacian slope continuous_laplacian compact_laplacian)

variable {f : Space → ℝ} {R r s : ℝ} {x y : Space}

structure Punctured (f : Space → ℝ) (R : ℝ) : Prop where
  pos : 0 < R
  smooth : ∀ x, 0 < ‖x‖ → ‖x‖ < 2*R → ContDiffAt ℝ 2 f x
  harmonic : ∀ x, 0 < ‖x‖ → ‖x‖ < R → laplacian f x = 0

def window (f : Space → ℝ) (s r : ℝ) (x : Space) : ℝ :=
  (Chain.cap r x - Chain.cap s x) * f x

open scoped Classical in
def shell (f : Space → ℝ) (r : ℝ) (x : Space) : ℝ :=
  if x = 0 then 0 else laplacian (fun z => Chain.cap r z * f z) x

theorem cap_far (hr : 0 < r) (hx : 3/2*r < ‖x‖) :
    ∀ᶠ y in 𝓝 x, Chain.cap r y = 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  exact Chain.cap_zero hr (le_of_lt hy)

theorem cap_near (hr : 0 < r) (hx : ‖x‖ < r) :
    ∀ᶠ y in 𝓝 x, Chain.cap r y = 1 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  exact Chain.cap_one hr (le_of_lt hy)

theorem window_inner (hs : 0 < s) (hsr : s ≤ r) (hx : ‖x‖ < s) :
    window f s r =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [cap_near hs hx,cap_near (hs.trans_le hsr) (hx.trans_le hsr)] with y h₁ h₂
  rw [window,h₁,h₂,sub_self,zero_mul]

theorem window_outer (hs : 0 < s) (hsr : s ≤ r) (hx : 3/2*r < ‖x‖) :
    window f s r =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [cap_far hs (by linarith : 3/2*s < ‖x‖),cap_far (hs.trans_le hsr) hx]
    with y h₁ h₂
  rw [window,h₁,h₂,sub_self,zero_mul]

theorem window_middle (hs : 0 < s) (hsx : 3/2*s < ‖x‖) (hxr : ‖x‖ < r) :
    window f s r =ᶠ[𝓝 x] f := by
  filter_upwards [cap_far hs hsx,cap_near ((norm_nonneg x).trans_lt hxr) hxr] with y h₁ h₂
  rw [window,h₁,h₂,sub_zero,one_mul]

theorem window_compact (f : Space → ℝ) (hs : 0 < s) (hsr : s ≤ r) :
    HasCompactSupport (window f s r) :=
  .of_support_subset_isCompact (isCompact_closedBall 0 (3/2*r)) fun x hx => by
    refine mem_closedBall_zero_iff.mpr (le_of_not_gt fun he => ?_)
    exact hx (window_outer hs hsr he).eq_of_nhds

theorem Punctured.window (h : Punctured f R) (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ R) :
    ContDiff ℝ 2 (window f s r) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : ‖x‖ < s
  · exact contDiffAt_const.congr_of_eventuallyEq (window_inner hs hsr hx)
  by_cases hu : 3/2*r < ‖x‖
  · exact contDiffAt_const.congr_of_eventuallyEq (window_outer hs hsr hu)
  exact ((Chain.contDiff_cap r).sub (Chain.contDiff_cap s)).contDiffAt.mul
    (h.smooth _ (hs.trans_le (not_lt.mp hx)) (by linarith))

theorem shell_outer (f : Space → ℝ) (hr : 0 < r) (hx : 3/2*r < ‖x‖) :
    shell f r x = 0 := by
  unfold shell
  split
  · rfl
  refine (Chain.laplacian_congr (g := fun _ => 0) ?_).trans (Chain.laplacian_const 0)
  exact (cap_far hr hx).mono fun _ he => by simp only [he,zero_mul]

theorem shell_compact (f : Space → ℝ) (hr : 0 < r) : HasCompactSupport (shell f r) :=
  .of_support_subset_isCompact (isCompact_closedBall 0 (3/2*r)) fun _ hx =>
    mem_closedBall_zero_iff.mpr (le_of_not_gt fun he => hx (shell_outer f hr he))

theorem Punctured.inner (h : Punctured f R) (hr : 0 < r) (hR : r ≤ R)
    (hx : ‖x‖ < r) : shell f r x = 0 := by
  unfold shell
  split
  · rfl
  rename_i hne
  refine (Chain.laplacian_congr (g := f) ?_).trans
    (h.harmonic _ (norm_pos_iff.mpr hne) (hx.trans_le hR))
  exact (cap_near hr hx).mono fun _ he => by simp only [he,one_mul]

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
