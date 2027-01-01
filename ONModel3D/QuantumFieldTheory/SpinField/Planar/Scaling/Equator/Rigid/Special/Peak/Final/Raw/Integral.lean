module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Transverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Once the common displacement is fixed, the apparent width loss
has disappeared. All transverse integrals range over a single compact ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

namespace Tile.Regular

variable {P : Tile} {L : ℝ} {q : Point 2}
variable (e : Regular P B L q)
include e

theorem transverse_continuous (z y : Point 2) : Continuous (P.transverse z y) := by
  by_cases hx : 1 ≤ ‖P.index y‖
  · have he : P.transverse z y = fun _ => 0 := by
      ext p
      simp only [transverse,weight_zero _ hx,zero_mul]
    rw [he]
    exact continuous_const
  have hs := e.bounded _ (le_of_not_ge hx)
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hc : ContinuousAt (fun p => (P.input (P.index y),p)) p :=
    (continuous_const.prodMk continuous_id').continuousAt
  exact continuousAt_const.mul ((form_smooth hs p).continuousAt.comp hc)

theorem body_continuous (hz : ‖z‖ ≤ 1) (w : Point 2) : Continuous (P.body z w) := by
  obtain ⟨C,hC,hf⟩ := uniform_form
  obtain ⟨D,hD,hw⟩ := uniform_weight
  have hd := e.transverse_diff (zero_le_one.trans hC) (zero_le_one.trans hD) hf hw hz
  let y (p : Point 2) := w - P.width • p
  let K := Tile.cost C D L / (P.side*P.speed)
  have hy : Continuous y := continuous_const.sub (continuous_const_smul P.width)
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have h₁ : Tendsto (fun r => K*‖y r-y p‖) (𝓝 p) (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      ((hy.continuousAt (x := p)).tendsto.sub_const (y p)).norm.const_mul K
  have h₂ := ((e.transverse_continuous z (y p)).continuousAt (x := p)).tendsto
  have h₃ : Tendsto (fun r => P.body z w r - P.transverse z (y p) r) (𝓝 p) (𝓝 0) := by
    exact squeeze_zero_norm (fun r => by
      rw [Real.norm_eq_abs]
      exact hd (y r) (y p) r) h₁
  change Tendsto (P.body z w) (𝓝 p) (𝓝 (P.transverse z (y p) p))
  simpa only [sub_add_cancel,zero_add] using h₃.add h₂

theorem body_zero (hp : 768 ≤ ‖p‖) (z w : Point 2) : P.body z w p = 0 :=
  e.transverse_zero hp z (w-P.width • p)

theorem body_integrable (hz : ‖z‖ ≤ 1) (w : Point 2) :
    Integrable (P.body z w) := by
  refine (e.body_continuous hz w).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0:Point 2) 768) ?_)
  intro p hp
  rw [mem_closedBall,dist_zero_right] at hp
  exact e.body_zero (le_of_not_ge hp) _ _

theorem test_localized (z : Point 2) : Function.support (P.test z) ⊆ closedBall (B • q) B := by
  intro w hw
  by_contra h
  apply hw
  unfold test
  suffices hz : ∀ p, P.body z w p = 0 by simp [hz]
  intro p
  by_cases hp : 768 ≤ ‖p‖
  · exact e.body_zero hp _ _
  let y := w-P.width • p
  by_cases hx : 1 ≤ ‖P.index y‖
  · change weight z (P.index y) * _ = 0
    rw [weight_zero _ hx,zero_mul]
  have hd := e.localize _ (le_of_not_ge hx)
  rw [e.sample_index] at hd
  have ht := dist_triangle w y (B • q)
  rw [show dist w y = P.width * ‖p‖ by
    rw [dist_eq_norm,show w-y = P.width • p from sub_sub_cancel ..,norm_smul,
      Real.norm_of_nonneg e.narrow.le]] at ht
  exact (h (show dist w (B • q) ≤ B by
    linarith only [hd,ht,mul_le_mul_of_nonneg_left (le_of_not_ge hp) e.narrow.le])).elim

end Tile.Regular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
