module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Middle
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith

/-! The open middle set meets the same endpoint tests and confines each individual change to its own tip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Metric Biarc
open Tip (east northward altitude)
open Bow.Shoulder (axis axis_dot)
open Latitude (belt widths)
open scoped RealInnerProductSpace Pointwise

variable {w d s t a b c r u v θ j m q : ℝ} {x y : Space} {z p : ℂ}

variable {F E : Set ℂ} {e : Bool} {f g : Frame}

open Loop.Ratio (radius)
variable {I : Set ℂ}

def Support (w : ℝ) (F E : Set ℂ) :=
  ∀ I : Set ℂ, IsOpen I → frontier I ⊆ frontier F ∪ frontier E → Rim 4 K w I

structure Data (e : Bool) (θ d s a u r w : ℝ) (F E : Set ℂ) : Prop where
  small : w ∈ tiny
  radial : r ∈ widths
  visible : Visible d
  open_left : IsOpen F
  open_right : IsOpen E
  rim : Support w F E
  nested : F ⊆ E
  inside : E ⊆ Physical.hull (radius (θ,r))
  left : Fits e d s a u r w (view θ r F)
  right : Fits e d s a u r w (view θ r E)

variable (h : Data e θ d s a u r w F E)

namespace Data
include h

theorem shade {z : ℂ} (hz : z ∈ view θ r E \ view θ r F) :
    Shade d s r w (stereo z) := by
  by_contra hn
  exact hz.2 ((h.left z hn).mpr ((h.right z hn).mp hz.1))

theorem move (ht : θ ∈ belt) {z : ℂ} (hz : z ∈ E \ F) :
    Shade d s r w (stereo (orbit (θ,r) • z)) := by
  apply h.shade
  rw [view,view,← smul_set_sdiff₀ (orbit_pos (z := (θ,r)) ⟨ht,h.radial⟩).ne']
  exact ⟨z,hz,rfl⟩

theorem rim_middle (ht : θ ∈ belt) : Rim 4 K w (middle θ d s r F E) :=
  h.rim _ (middle_open h.open_left h.open_right θ d s r)
    (edge h.small h.radial h.open_left h.open_right fun _ hz => h.move ht hz)

theorem between (hi : F ⊆ I) (hj : I ⊆ E) :
    Fits e d s a u r w (view θ r I) := by
  intro z hz
  exact ⟨fun hy => (h.right z hz).mp (image_mono hj hy),
    fun hy => image_mono hi ((h.left z hz).mpr hy)⟩

theorem inclusions :
    F ⊆ middle θ d s r F E ∧ middle θ d s r F E ⊆ E :=
  ⟨subset_union_left,union_subset h.nested inter_subset_left⟩

theorem fits : Fits e d s a u r w (view θ r (middle θ d s r F E)) :=
  h.between h.inclusions.1 h.inclusions.2

theorem first :
    view θ r (middle θ d s r F E) \ view θ r F ⊆ closedBall (anchor d s 1 r) (K*w) := by
  rintro _ ⟨⟨z,hz,rfl⟩,hn⟩
  have hi := (show z ∈ F ∨ z ∈ E ∩ fence θ d s r from hz).resolve_left
    fun ha => hn ⟨z,ha,rfl⟩
  have hc := h.shade (show orbit (θ,r) • z ∈ view θ r E \ view θ r F from
    ⟨⟨z,hi.1,rfl⟩,hn⟩)
  have he := fence_left h.small h.radial hc (stereo_unit _) (le_of_lt hi.2)
  exact closedBall_subset_closedBall (show 100*w ≤ K*w by unfold K; linarith only [h.small.1])
    (localized h.visible (by norm_num : (1:ℝ)^2 = 1) h.radial h.small (by rwa [one_mul]))

theorem last :
    view θ r E \ view θ r (middle θ d s r F E) ⊆ closedBall (anchor d s (-1) r) (K*w) := by
  rintro _ ⟨⟨z,hz,rfl⟩,hn⟩
  have hc := h.shade (show orbit (θ,r) • z ∈ view θ r E \ view θ r F from
    ⟨⟨z,hz,rfl⟩,fun hh => hn (image_mono h.inclusions.1 hh)⟩)
  have he := (hc.located (stereo_unit _) h.small.1 h.radial).resolve_left
    (fun hh => hn ⟨z,.inr ⟨hz,hh.trans_lt (by linarith only [h.small.2])⟩,rfl⟩)
  exact closedBall_subset_closedBall (show 100*w ≤ K*w by unfold K; linarith only [h.small.1])
    (localized h.visible (by norm_num : (-1:ℝ)^2 = 1) h.radial h.small
      (by rwa [neg_one_mul,← sub_eq_add_neg]))

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
