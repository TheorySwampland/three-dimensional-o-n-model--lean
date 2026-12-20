module

public import ONModel3D.Definition
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.DerivativeTest

/-! The minimum principle of center-plane/normal.md, lines 49–63.
Only the second derivatives of the coordinate restrictions are used. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter
open scoped Topology

def LineSecond (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ t, HasDerivAt f (g t) t) ∧ HasDerivAt g a 0

theorem LineSecond.nonneg {f : ℝ → ℝ} {a : ℝ} (h : LineSecond f a)
    (hm : IsLocalMin f 0) : 0 ≤ a := by
  obtain ⟨g, hf, hg⟩ := h
  have he : deriv (deriv f) 0 = a := by
    rw [show deriv f = g from funext fun t => (hf t).deriv, hg.deriv]
  refine le_of_not_gt fun ha => ?_
  have hmax := isLocalMax_of_deriv_deriv_neg (he.trans_lt ha) hm.deriv_eq_zero (hf 0).continuousAt
  have hconst : f =ᶠ[𝓝 0] (fun _ => f 0) := by
    filter_upwards [hmax, hm] with x hx hy
    exact le_antisymm hx hy
  have hz := hconst.deriv.deriv.self_of_nhds
  rw [he, deriv_const', deriv_const] at hz
  exact ha.ne hz

variable {N : ℕ+} {U : SpinSpace N → ℝ} {β : ℝ}

theorem nonneg_at_localMin (hβ : 0 < β) {x : SpinSpace N} (hm : IsLocalMin U x)
    {A : Fin N → ℝ} (hd : ∀ i, LineSecond (fun t => U (x + t • EuclideanSpace.single i (1 : ℝ))) (A i))
    (hs : (∑ i, A i) ≤ β^2 * U x) : 0 ≤ U x := by
  refine nonneg_of_mul_nonneg_right ((Finset.sum_nonneg fun i _ => (hd i).nonneg ?_).trans hs)
    (sq_pos_of_pos hβ)
  let L (t : ℝ) := x + t • EuclideanSpace.single i (1 : ℝ)
  have hl : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hm' : IsLocalMin U (L 0) := by simpa only [L, zero_smul, add_zero] using hm
  exact hm'.comp_continuous hl.continuousAt

theorem nonneg_on_ball (hβ : 0 < β) (hc : Continuous U) (hs : ∀ x : Spin N, 0 ≤ U x.val)
    (hd : ∀ x : SpinSpace N, ∃ A : Fin N → ℝ,
      (∀ i, LineSecond (fun t => U (x + t • EuclideanSpace.single i (1 : ℝ))) (A i)) ∧
      (∑ i, A i) = β^2 * U x) {x : SpinSpace N} (hx : ‖x‖ ≤ 1) : 0 ≤ U x := by
  have hx' : x ∈ Metric.closedBall (0 : SpinSpace N) 1 := mem_closedBall_zero_iff.mpr hx
  obtain ⟨y, hy, hm⟩ := (isCompact_closedBall (0 : SpinSpace N) 1).exists_isMinOn
    ⟨x, hx'⟩ hc.continuousOn
  refine le_trans ?_ (hm hx')
  rcases (mem_closedBall_zero_iff.mp hy).lt_or_eq with h | h
  · obtain ⟨A, ha, he⟩ := hd y
    exact nonneg_at_localMin hβ
      (hm.isLocalMin (Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr h))) ha he.le
  · exact hs ⟨y, mem_sphere_zero_iff_norm.mpr h⟩

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
