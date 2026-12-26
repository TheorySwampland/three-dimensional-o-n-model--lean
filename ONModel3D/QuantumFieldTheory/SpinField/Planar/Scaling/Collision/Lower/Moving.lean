module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Cross
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Moving.One
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Moving.Three
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! The outer label varies near a nonzero point while the inner
label approaches zero. Boundedness of the reference reading allows
the outer coefficient to be evaluated at the moving label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter QFTInfra.Foundation
open Pole (leg tip)
open Cloud (joint)
open scoped Topology

def kernel (ν : State) (z : UnitFn) (Δ c : ℝ) (x y : Point 2) :=
  joint ν z [0,0,(wall c).mirror x] [y,image c,image c] /
    powerKernel Δ 0 x / powerKernel Δ 0 y

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {b : ℕ → ℝ}

private theorem normalize (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) {x : Point 2} (hx : x ≠ 0)
    {F : Point 2 × Point 2 → ℝ} {G : Point 2 → ℝ} {a : ℝ}
    (hf : Tendsto (fun p => F p - a * leg ν z Δ tip p.1) ((𝓝[≠] 0) ×ˢ 𝓝 x) (𝓝 0))
    (hG : Tendsto G (𝓝 x) (𝓝 (a / powerKernel Δ 0 x))) :
    Tendsto (fun p => F p / powerKernel Δ 0 p.2 - G p.2 * leg ν z Δ tip p.1)
      ((𝓝[≠] 0) ×ˢ 𝓝 x) (𝓝 0) := by
  let L := (𝓝[≠] (0 : Point 2)) ×ˢ 𝓝 x
  have h₂ : Tendsto Prod.snd L (𝓝 x) := tendsto_snd
  have hp := tendsto_origin Δ h₂ hx
  have hn := (powerKernel_pos Δ hx.symm).ne'
  have he := ((tendsto_const_nhds (x := a)).div hp hn).sub (hG.comp h₂)
  rw [sub_self] at he
  obtain ⟨A, _, _, ha⟩ := Pole.leg_bound h hg hu
  have hb : ∀ᶠ v : Point 2 in 𝓝[≠] 0, |leg ν z Δ tip v| ≤ A := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : Point 2) (by norm_num : (0 : ℝ) < 1/16))] with v hv hv'
    obtain ⟨h₀, h₁⟩ := ha (Pole.unit_tip Δ) (norm_pos_iff.mpr hv)
      ((dist_zero_right v).symm.trans_le (Metric.mem_ball.mp hv').le)
    rwa [abs_of_nonneg h₀]
  have hm := he.zero_mul_isBoundedUnder_le (g := fun p => leg ν z Δ tip p.1)
    (isBoundedUnder_of_eventually_le (a := A) (by
      simp only [Function.comp_apply, Real.norm_eq_abs]
      exact tendsto_fst.eventually hb))
  have ht := (hf.div hp hn).add hm
  rw [zero_div, add_zero] at ht
  refine ht.congr fun p => ?_
  simp only [Pi.div_apply, Function.comp_apply]
  ring

private theorem outer_leg (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) {c : ℝ} {x : Point 2}
    (hx : 0 < x 0) (hx' : x 0 < c) :
    Tendsto (leg ν z Δ (image c)) (𝓝 x)
      (𝓝 (joint ν z [0,(wall c).mirror x] [image c,image c] / powerKernel Δ 0 x)) := by
  have hx₀ : x ≠ 0 := fun e => hx.ne' (congrFun e 0)
  have ht : x 0 < image c 0 := by rw [image_apply]; linarith only [hx, hx']
  have hne : x ≠ image c := fun e => ht.ne (congrFun e 0)
  obtain ⟨w, hw⟩ := Cloud.isolated_left (x := 0) (U := []) (V := [x,image c])
    (by simp [hx, hx.trans ht])
  have hr := Cloud.resolved_one h hg hu hc hw (by simp [hne]) 2
  have ht' : Tendsto (fun y => joint ν z [0,0] [y,image c]) (𝓝 x)
      (𝓝 (joint ν z [0,0] [x,image c])) := by
    refine hr.tendsto_joint h hg (hw.replicate_disjoint (by simp) 2)
      (A := fun _ => [0,0]) (B := fun y => [y,image c]) ?_ ?_
    · exact fun _ hδ => Eventually.of_forall fun _ => Cloud.Close.refl hδ _
    intro δ hδ
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    exact List.Forall₂.cons (Metric.mem_ball.mp hy) (Cloud.Close.refl hδ _)
  rw [mirror_leg h hg hu hc hx hx']
  exact ht'.div (tendsto_origin Δ tendsto_id hx₀) (powerKernel_pos Δ hx₀.symm).ne'

theorem moving_cross (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) {c : ℝ} {x : Point 2}
    (hx : 0 < x 0) (hx' : x 0 < c) :
    Tendsto (fun p : Point 2 × Point 2 => kernel ν z Δ c p.2 p.1 -
      leg ν z Δ (image c) p.2 * leg ν z Δ tip p.1) ((𝓝[≠] 0) ×ˢ 𝓝 x) (𝓝 0) := by
  have hx₀ : x ≠ 0 := fun e => hx.ne' (congrFun e 0)
  have hm : 0 < (wall c).mirror x 0 := by rw [mirror_apply]; linarith only [hx, hx']
  have ht : (wall c).mirror x 0 < image c 0 := by rw [mirror_apply, image_apply]; linarith only [hx]
  have hp : Tendsto (fun p : Point 2 × Point 2 => (p.1, (wall c).mirror p.2))
      ((𝓝[≠] 0) ×ˢ 𝓝 x) ((𝓝[≠] 0) ×ˢ 𝓝 ((wall c).mirror x)) :=
    tendsto_fst.prodMk (((wall c).continuous_mirror.tendsto x).comp tendsto_snd)
  have hcomp := (Pole.moving_three h hg hu hc (a := (wall c).mirror x) (y := image c) hm ht).comp hp
  simp only [Function.comp_def] at hcomp
  have houter := outer_leg h hg hu hc (x := x) (c := c) hx hx'
  have he := normalize h hg hu hx₀
    (a := joint ν z [0,(wall c).mirror x] [image c,image c]) (G := leg ν z Δ (image c))
    (F := fun p => joint ν z [0,0,(wall c).mirror p.2] [p.1,image c,image c] / powerKernel Δ 0 p.1)
    hcomp houter
  refine he.congr fun p => ?_
  exact congrArg (fun t => t - leg ν z Δ (image c) p.2 * leg ν z Δ tip p.1) (div_right_comm _ _ _)

theorem moving_contact (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) {x : Point 2} (hx : x ≠ 0) :
    Tendsto (fun p : Point 2 × Point 2 => leg ν z Δ p.2 p.1 / powerKernel Δ 0 p.2 -
      1 * leg ν z Δ tip p.1) ((𝓝[≠] 0) ×ˢ 𝓝 x) (𝓝 0) := by
  refine normalize h hg hu hx (F := fun p => leg ν z Δ p.2 p.1) (G := fun _ => 1)
    (Pole.moving_one h hg hu hc hx) ?_
  rw [div_self (powerKernel_pos Δ hx.symm).ne']
  exact tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
end
