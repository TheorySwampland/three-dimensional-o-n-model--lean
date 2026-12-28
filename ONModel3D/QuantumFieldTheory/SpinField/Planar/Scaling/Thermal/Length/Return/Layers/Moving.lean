module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! Normalized moving comparisons at the cross term and the contact term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open Collision.Lower (wall image mirror_apply image_apply)
open Pole (tip)
open Leg (legAt approach approach_le)
open scoped Topology

def kernelAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (c : ℝ) (x y : Point 2) :=
  joint U ν z [0,0,(wall c).mirror x] [y,image c,image c] /
    Γ.kernel 0 x / Γ.kernel 0 y

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {U : Tail}

private theorem normalize_at (h : SampleAt ν S z μ Γ U) {K : ℝ} {x : Point 2} (hx : x ≠ 0)
    {F : Point 2 × Point 2 → ℝ} {G : Point 2 → ℝ} {a : ℝ}
    (hf : Tendsto (fun p => F p - a * legAt U ν z Γ tip p.1) (approach Γ K ×ˢ 𝓝 x) (𝓝 0))
    (hG : Tendsto G (𝓝 x) (𝓝 (a / Γ.kernel 0 x))) :
    Tendsto (fun p => F p / Γ.kernel 0 p.2 - G p.2 * legAt U ν z Γ tip p.1)
      (approach Γ K ×ˢ 𝓝 x) (𝓝 0) := by
  let L := approach Γ K ×ˢ 𝓝 x
  have h₂ : Tendsto Prod.snd L (𝓝 x) := tendsto_snd
  have hp := tendsto_origin_at h.control h₂ hx
  have hn := (Ring.Control.kernel_pos Γ hx.symm).ne'
  have he := ((tendsto_const_nhds (x := a)).div hp hn).sub (hG.comp h₂)
  rw [sub_self] at he
  have hb : ∀ᶠ v : Point 2 in 𝓝[≠] 0, |legAt U ν z Γ tip v| ≤ 2 := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    obtain ⟨h₀, h₁⟩ := Leg.leg_bound_at h (Leg.unit_tip_at h) hv
    rwa [abs_of_nonneg h₀]
  have hm := he.zero_mul_isBoundedUnder_le (g := fun p => legAt U ν z Γ tip p.1)
    (isBoundedUnder_of_eventually_le (a := 2) (by
      simp only [Function.comp_apply, Real.norm_eq_abs]
      exact tendsto_fst.eventually (hb.filter_mono (approach_le Γ K))))
  have ht := (hf.div hp hn).add hm
  rw [zero_div, add_zero] at ht
  refine ht.congr fun p => ?_
  simp only [Pi.div_apply, Function.comp_apply]
  ring

private theorem outer_leg_at (h : SampleAt ν S z μ Γ U) {c : ℝ} {x : Point 2}
    (hx : 0 < x 0) (hx' : x 0 < c) :
    Tendsto (legAt U ν z Γ (image c)) (𝓝 x)
      (𝓝 (joint U ν z [0,(wall c).mirror x] [image c,image c] / Γ.kernel 0 x)) := by
  have hx₀ : x ≠ 0 := fun e => hx.ne' (congrFun e 0)
  have ht : x 0 < image c 0 := by rw [image_apply]; linarith only [hx, hx']
  have hne : x ≠ image c := fun e => ht.ne (congrFun e 0)
  obtain ⟨w, hw⟩ := Cloud.isolated_left (x := 0) (U := []) (V := [x,image c])
    (by simp [hx, hx.trans ht])
  have hr := resolved_one_at h hw (by simp [hne]) 2
  have ht' : Tendsto (fun y => joint U ν z [0,0] [y,image c]) (𝓝 x)
      (𝓝 (joint U ν z [0,0] [x,image c])) := by
    refine hr.tendsto_joint_at h (hw.replicate_disjoint (by simp) 2)
      (A := fun _ => [0,0]) (B := fun y => [y,image c]) ?_ ?_
    · exact fun _ hδ => Eventually.of_forall fun _ => Cloud.Close.refl hδ _
    intro δ hδ
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    exact List.Forall₂.cons (Metric.mem_ball.mp hy) (Cloud.Close.refl hδ _)
  rw [mirror_leg_at h hx hx']
  exact ht'.div (tendsto_origin_at h.control tendsto_id hx₀)
    (Ring.Control.kernel_pos Γ hx₀.symm).ne'

theorem moving_cross_at (h : SampleAt ν S z μ Γ U) {K : ℝ} (hK : 0 < K)
    {c : ℝ} {x : Point 2} (hx : 0 < x 0) (hx' : x 0 < c) :
    Tendsto (fun p : Point 2 × Point 2 => kernelAt U ν z Γ c p.2 p.1 -
      legAt U ν z Γ (image c) p.2 * legAt U ν z Γ tip p.1) (approach Γ K ×ˢ 𝓝 x) (𝓝 0) := by
  have hx₀ : x ≠ 0 := fun e => hx.ne' (congrFun e 0)
  have hm : 0 < (wall c).mirror x 0 := by rw [mirror_apply]; linarith only [hx, hx']
  have ht : (wall c).mirror x 0 < image c 0 := by rw [mirror_apply, image_apply]; linarith only [hx]
  have hp : Tendsto (fun p : Point 2 × Point 2 => (p.1, (wall c).mirror p.2))
      (approach Γ K ×ˢ 𝓝 x) (approach Γ K ×ˢ 𝓝 ((wall c).mirror x)) :=
    tendsto_fst.prodMk (((wall c).continuous_mirror.tendsto x).comp tendsto_snd)
  have hcomp := (Leg.moving_three_at h hK (a := (wall c).mirror x) (y := image c) hm ht).comp hp
  simp only [Function.comp_def] at hcomp
  have houter := outer_leg_at h (x := x) (c := c) hx hx'
  have he := normalize_at h (K := K) hx₀
    (a := joint U ν z [0,(wall c).mirror x] [image c,image c]) (G := legAt U ν z Γ (image c))
    (F := fun p => joint U ν z [0,0,(wall c).mirror p.2] [p.1,image c,image c] / Γ.kernel 0 p.1)
    hcomp houter
  refine he.congr fun p => ?_
  exact congrArg (fun t => t - legAt U ν z Γ (image c) p.2 * legAt U ν z Γ tip p.1)
    (div_right_comm _ _ _)

theorem moving_contact_at (h : SampleAt ν S z μ Γ U) {K : ℝ} (hK : 0 < K)
    {x : Point 2} (hx : x ≠ 0) :
    Tendsto (fun p : Point 2 × Point 2 => legAt U ν z Γ p.2 p.1 / Γ.kernel 0 p.2 -
      1 * legAt U ν z Γ tip p.1) (approach Γ K ×ˢ 𝓝 x) (𝓝 0) := by
  refine normalize_at h (K := K) hx (F := fun p => legAt U ν z Γ p.2 p.1) (G := fun _ => 1)
    (Leg.moving_one_at h hK hx) ?_
  rw [div_self (Ring.Control.kernel_pos Γ hx.symm).ne']
  exact tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers
end
