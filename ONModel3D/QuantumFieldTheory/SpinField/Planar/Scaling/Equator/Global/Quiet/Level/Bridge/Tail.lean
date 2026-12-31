module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Move a cutoff down the common right-hand strip. At a negative
tangential coordinate the window remains on the changed side
of the junction and the opposite strip stays outside it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Biarc Wing
open Pivot.Tent (Data Slice window)
open Refined.Cell (Seam)
open scoped RealInnerProductSpace

structure Tail (f : Frame) (a b R l : ℝ) (N U Z : Set ℂ) : Prop where
  radius : R ∈ Ioc (0:ℝ) (1/10^80)
  size : l ∈ Ioc (0:ℝ) (R/4)
  base : ‖f.base-north‖ ≤ 1/10^40
  normal : ‖f.normal-triple 0 1 0‖ ≤ 1/100
  floor : |a| ≤ 10
  roof : |b| ≤ 10
  less : a < b
  mono : N ⊆ U
  apart : Disjoint U Z
  band : ∀ z ∈ U, z ∉ N → z ∈ f.disk R ∧ z ∈ gate f 0
  left : ∀ z ∈ f.disk R, z ∈ gate f 0 → (z ∈ N ↔ 0 < f.score a (stereo z))
  right : ∀ z ∈ f.disk R, z ∈ gate f 0 → (z ∈ U ↔ 0 < f.score b (stereo z))
  remote : Disjoint Z (gate f 0)

def atCut (f : Frame) (N U : Set ℂ) (x : ℝ) := stage f f x 0 N U

namespace Tail

variable {f : Frame} {N U Z : Set ℂ} {a b R l x u : ℝ} {z : ℂ}
    (h : Tail f a b R l N U Z)
include h

theorem finish : atCut f N U 0 = U := by
  refine Subset.antisymm (stage_subset h.mono) ?_
  intro z hz
  by_cases hn : z ∈ N
  · exact .inl hn
  exact .inr ⟨hz,(h.band z hz hn).2,(h.band z hz hn).2⟩

theorem small (hx : x ∈ Ico (-l) 0) : Wing.length x ∈ Ioc (0:ℝ) (1/10^80) := by
  refine ⟨length_pos hx.2,?_⟩
  unfold Wing.length
  linarith only [hx.1,h.size.2,h.radius.2]

theorem data (hx : x ∈ Ico (-l) 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    Data f b a x (Wing.length x) := by
  refine ⟨h.small hx,?_,h.roof.trans (by norm_num),h.floor.trans (by norm_num),
    h.less,hb,ha,h.base,h.normal⟩
  rw [abs_of_neg hx.2,Wing.length]
  linarith only

theorem inside (hx : x ∈ Ico (-l) 0) (hz : z ∈ window f x (Wing.length x)) :
    z ∈ f.disk R ∧ z ∈ gate f 0 := by
  have hd : ‖stereo z-Pivot.center f x‖ < 2*(-x/10^8) := hz
  constructor
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (Pivot.center f x) _).trans_lt ?_
    rw [Pivot.center_base,abs_of_neg hx.2]
    linarith only [hd,hx.1,h.size.2,h.radius.1]
  have hh := (Pivot.Tent.near_coordinate f (stereo z) x).trans_lt hd
  change ⟪f.tangent,stereo z⟫ < 0
  linarith only [(abs_lt.mp hh).2,hx.2]

theorem window_gap (hx : x ∈ Ico (-l) 0) (hu : u ≤ x+Wing.length x/50000) :
    atCut f N U u \ closure (atCut f N U x) ⊆ window f x (Wing.length x) := by
  intro z hz
  have hn : z ∉ N := fun hi => hz.2 (subset_closure (.inl hi))
  obtain ⟨hv,ht,hy⟩ := hz.1.resolve_left hn
  have hi : x ≤ coord f (stereo z) :=
    le_of_not_gt fun hh => hz.2 (subset_closure (.inr ⟨hv,hh,hy⟩))
  have hh := h.band z hv hn
  have hg : between f a b (stereo z) :=
    ⟨le_of_not_gt (fun h' => hn ((h.left z hh.1 hy).mpr h')),(h.right z hh.1 hy).mp hv⟩
  have ha := h.floor.trans (by norm_num : (10:ℝ) ≤ 11)
  have hb := h.roof.trans (by norm_num : (10:ℝ) ≤ 11)
  have hd : ‖stereo z-f.base‖ ≤ 1/100 :=
    (le_of_lt hh.1).trans (by linarith only [h.radius.2])
  have hc := band_chord ha hb (stereo_unit z) hd hg
  rw [abs_of_neg (show coord f (stereo z) < 0 from hy)] at hc
  have he : ‖stereo z-f.base‖ ≤ 3*10^8*Wing.length x := by
    unfold Wing.length
    linarith only [hi,hc]
  refine (band_center ha hb (stereo_unit z) hg).trans_lt ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hi)]
  change coord f (stereo z) < u at ht
  have hp := h.small hx
  linarith only [ht,hu,pow_le_pow_left₀ (norm_nonneg _) he 2,
    mul_le_mul_of_nonneg_right hp.2 hp.1.le,hp.1]

end Tail

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
