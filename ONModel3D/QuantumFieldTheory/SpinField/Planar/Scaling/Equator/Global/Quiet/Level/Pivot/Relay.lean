module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Move
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Delete the same observation in two different pivot charts. The
closure is taken on the sphere, so taking its complement commutes with
both local changes of coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Metric Real Set Biarc
open Strong.Opening (exterior)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped RealInnerProductSpace

variable {f : Frame} {r : ℝ} {Y : Set Space}

def shielded (Y : Set Space) : Set Space := (closure (stereo '' (stereo ⁻¹' Y)))ᶜ

theorem guard_open (Y : Set Space) : IsOpen (shielded Y) := isClosed_closure.isOpen_compl

theorem guard_out (Y : Set Space) : (closure Y)ᶜ ⊆ shielded Y :=
  compl_subset_compl.mpr (closure_mono (image_preimage_subset _ _))

theorem stereo_injective : Function.Injective stereo := by
  intro z w h
  have he := Strong.Chord.distance_sq z w
  rw [h,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),eq_div_iff (by positivity),zero_mul] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [he])))

theorem chart_injective (f : Frame) : Function.Injective (chart f) := by
  intro z w h
  have he := chart_dist f z w
  rw [h,sub_self,norm_zero] at he
  exact stereo_injective (sub_eq_zero.mp (norm_eq_zero.mp he.symm))

theorem Local.guard_stereo (h : Local f Y) (hf : -(3/4:ℝ) ≤ f.base 0) :
    stereo ⁻¹' shielded Y = exterior (stereo ⁻¹' Y) := by
  have hb : Bornology.IsBounded (stereo ⁻¹' Y) :=
    (f.disk_bounded hf (le_refl (1/100:ℝ))).subset fun _ hz => h _ hz
  rw [shielded,← image_closure_of_isCompact hb.isCompact_closure stereo_continuous.continuousOn,
    preimage_compl,preimage_image_eq _ stereo_injective]
  rfl

theorem Local.guard_chart {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {G : Ground H} {ξ : ℝ → H} (h : Local f Y)
    (m : Frame.Move G ξ (axis 0) f) :
    chart f ⁻¹' shielded Y = exterior (chart f ⁻¹' Y) := by
  have he : stereo '' (stereo ⁻¹' Y) = chart f '' (chart f ⁻¹' Y) := by
    conv_lhs => rw [← h.image m,image_image]
    exact Set.image_congr fun _ hz => move_chart m (h.inside hz)
  rw [shielded,he,← image_closure_of_isCompact h.bounded.isCompact_closure
    (chart_continuous f).continuousOn,preimage_compl,preimage_image_eq _ (chart_injective f)]
  rfl

theorem chart_ball (f : Frame) (hr : r ∈ Ioc (0:ℝ) (1/100)) :
    ∃ t ∈ Icc r (2*r), chart f ⁻¹' ball f.base r = ball 0 t := by
  obtain ⟨t,ht,hh⟩ := Strong.Hinge.axial_radius f hr
  refine ⟨t,ht,?_⟩
  rw [← hh]
  ext z
  rw [mem_preimage,mem_ball,dist_eq_norm,← chart_zero f,chart_dist]
  change ‖stereo z-stereo 0‖ < r ↔ ‖stereo z-north‖ < r
  exact Iff.of_eq (congrArg (fun y => ‖stereo z-y‖ < r) (axis_base 0).symm)

theorem patch_norm {z : ℂ} (hr : r ≤ 1) (hz : chart f z ∈ ball f.base r) : ‖z‖ < 2*r := by
  rw [mem_ball,dist_eq_norm,← chart_zero f,chart_dist,← axis_base 0] at hz
  exact Strong.Hinge.axial_bound f hr hz

theorem forward_gap {s : ℝ} {z : ℂ} (hs : 0 ≤ s) (hz : z ∈ forwardZone r s) :
    20*|⟪f.normal,chart f z⟫| < ⟪f.tangent,chart f z⟫ + 200*s := by
  rw [chart_normal,chart_tangent,stereo_two,stereo_one,abs_div,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_pos (by positivity : 0 < 4+‖z‖^2),
    ← mul_div_assoc,← sub_lt_iff_lt_add',← sub_div,div_lt_iff₀ (by positivity)]
  linarith only [show 20*|z.im| < z.re+200*s from hz.2,mul_nonneg hs (sq_nonneg ‖z‖)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end

/-! Extend a local condition from one pivot ball to the other in
two stages. In each forward corridor the current region agrees with
the next region. The outer ball need not shrink with the inner one. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Metric Real Set Biarc
open scoped RealInnerProductSpace

variable {f k : Frame} {y : Space} {z : ℂ} {a b r s : ℝ}

theorem tangent_chord (f : Frame) (hy : ‖y‖ = 1) (hd : ‖y-f.base‖ ≤ 1) :
    ‖y-f.base‖ ≤ 2*(|⟪f.tangent,y⟫| + |⟪f.normal,y⟫|) := by
  have hi := f.coordinates y
  rw [real_inner_self_eq_norm_sq,hy] at hi
  have hh := chord f.norm_base hy
  have hl : 0 ≤ 1-⟪f.base,y⟫ := by rw [hh]; positivity
  have hu : 1-⟪f.base,y⟫ ≤ 1/2 := by
    rw [hh]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hd 2]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,add_sq,sq_abs,sq_abs]
  linarith only [hi,hh,hl,mul_le_mul_of_nonneg_right hu hl,
    mul_nonneg (abs_nonneg ⟪f.tangent,y⟫) (abs_nonneg ⟪f.normal,y⟫)]

theorem forward_distance (f : Frame) (hr : r ≤ 1/1000) (hs : 0 ≤ s)
    (hz : z ∈ forwardZone r s) :
    ‖chart f z-f.base‖ ≤ 3*⟪f.tangent,chart f z⟫ + 1000*s := by
  have hd := tangent_chord f (chart_unit f z) ((chart_close f z).trans
    (by linarith only [mem_ball_zero_iff.mp hz.1,hr]))
  have hh := forward_gap (f := f) hs hz
  rcases le_total 0 ⟪f.tangent,chart f z⟫ with h|h
  · rw [abs_of_nonneg h] at hd
    linarith only [h,hd,hh,hs]
  rw [abs_of_nonpos h] at hd
  linarith only [hd,hh,hs,abs_nonneg ⟪f.normal,chart f z⟫]

structure Relay (f k : Frame) (a b s : ℝ) : Prop where
  chip : 0 < s
  room : 10000*s ≤ a
  outer : 4*a ≤ b
  size : b ≤ 1/2000
  offset : ‖k.base-f.base‖ ≤ a/8
  opposed : ‖f.tangent+k.tangent‖ ≤ 1/4

def link (f k : Frame) (a b : ℝ) :=
  ball f.base a ∪ (ball k.base b ∩ {y : Space | ⟪f.tangent,y⟫ < a/4})

theorem link_open (f k : Frame) (a b : ℝ) : IsOpen (link f k a b) :=
  isOpen_ball.union (isOpen_ball.inter (isOpen_lt
    (continuous_const.inner continuous_id) continuous_const))

namespace Relay

variable (h : Relay f k a b s)
include h

theorem small : 0 < a := by linarith only [h.chip,h.room]

theorem connected : link f k a b ⊆ ball k.base b := by
  refine union_subset ?_ inter_subset_left
  intro y hy
  have hu := h.offset
  rw [norm_sub_rev] at hu
  rw [mem_ball,dist_eq_norm] at hy ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ f.base _).trans_lt
    (by linarith only [hy,hu,h.outer,h.small])

theorem local_link : Local f (link f k a b) := by
  intro y hy
  have hh := mem_ball.mp (h.connected hy)
  rw [dist_eq_norm] at hh
  exact (norm_sub_le_norm_sub_add_norm_sub _ k.base _).trans_lt
    (by linarith only [hh,h.offset,h.outer,h.size])

theorem first (hr : r ≤ 1/1000) (hz : z ∈ forwardZone r s)
    (hl : chart f z ∈ link f k a b) : chart f z ∈ ball f.base a := by
  rcases hl with he|he
  · exact he
  rw [mem_ball,dist_eq_norm]
  have hi := forward_distance f hr h.chip.le hz
  linarith only [hi,show ⟪f.tangent,chart f z⟫ < a/4 from he.2,h.room,h.small]

theorem second (hr : r ≤ 1/1000) (hz : z ∈ forwardZone r s)
    (hl : chart k z ∈ ball k.base b) : chart k z ∈ link f k a b := by
  have hh := (le_abs_self _).trans (abs_real_inner_le_norm (f.tangent+k.tangent) (chart k z-k.base))
  have hu := hh.trans (mul_le_mul_of_nonneg_right h.opposed (norm_nonneg _))
  have hb := (le_abs_self _).trans (abs_real_inner_le_norm f.tangent (k.base-f.base))
  rw [inner_sub_right,f.tb,sub_zero,f.norm_tangent,one_mul] at hb
  rw [inner_add_left,inner_sub_right,inner_sub_right,k.tb] at hu
  refine .inr ⟨hl,?_⟩
  change ⟪f.tangent,chart k z⟫ < a/4
  linarith only [hu,hb,h.offset,forward_distance k hr h.chip.le hz,
    norm_nonneg (chart k z-k.base),h.room,h.small]

end Relay
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
