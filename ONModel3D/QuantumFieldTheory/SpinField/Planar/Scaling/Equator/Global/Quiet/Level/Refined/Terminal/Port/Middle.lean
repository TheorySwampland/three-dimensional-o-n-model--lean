module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Shoulder
import Mathlib.Tactic.Linarith

/-! Separate the two changing ends by an open fence without introducing any new boundary arc. -/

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

def fence (θ d s r : ℝ) :=
  {z : ℂ | ‖stereo (orbit (θ,r) • z) - axis (d+r) s‖ < 1/4}

def middle (θ d s r : ℝ) (F E : Set ℂ) := F ∪ (E ∩ fence θ d s r)

def distance (θ d s r : ℝ) (z : ℂ) := ‖stereo (orbit (θ,r) • z)-axis (d+r) s‖

theorem continuous_distance (θ d s r : ℝ) : Continuous (distance θ d s r) := by
  have hc : Continuous (fun z : ℂ => orbit (θ,r) • z) := by fun_prop
  exact ((stereo_continuous.comp hc).sub continuous_const).norm

theorem fence_open (θ d s r : ℝ) : IsOpen (fence θ d s r) :=
  isOpen_lt (continuous_distance θ d s r) (show Continuous (fun _ : ℂ => (1:ℝ)/4) from continuous_const)

theorem fence_closed {y : ℂ} (hy : y ∈ closure (fence θ d s r)) :
    ‖stereo (orbit (θ,r) • y)-axis (d+r) s‖ ≤ 1/4 := by
  have h : fence θ d s r ⊆ {z | distance θ d s r z ≤ 1/4} := fun z hh => (show distance θ d s r z < 1/4 from hh).le
  exact closure_minimal h (isClosed_le (continuous_distance θ d s r) continuous_const) hy

theorem middle_open (hf : IsOpen F) (he : IsOpen E) (θ d s r : ℝ) :
    IsOpen (middle θ d s r F E) := hf.union (he.inter (fence_open θ d s r))

theorem fence_left (hw : w ∈ tiny) (hr : r ∈ widths) (hs : Shade d s r w x)
    (hx : ‖x‖ = 1) (hn : ‖x-axis (d+r) s‖ ≤ 1/4) :
    ‖x-axis (d+r) s‖ ≤ 10*w := by
  refine (hs.located hx hw.1 hr).resolve_right ?_
  intro h
  have he := norm_sub_le_norm_sub_add_norm_sub (axis (d+r) s) x (axis (d-r) s)
  rw [norm_sub_rev _ x] at he
  linarith only [he,h,hn,separate hr d s,hw.2]

theorem edge (hw : w ∈ tiny) (hr : r ∈ widths) (hf : IsOpen F) (he : IsOpen E)
    (hc : ∀ z ∈ E \ F, Shade d s r w (stereo (orbit (θ,r) • z))) :
    frontier (middle θ d s r F E) ⊆ frontier F ∪ frontier E := by
  intro z hz
  rw [frontier,(middle_open hf he θ d s r).interior_eq] at hz
  have hn : z ∉ F := fun h => hz.2 (.inl h)
  have hh := hz.1
  rw [middle,closure_union] at hh
  rcases hh with h|h
  · left
    rw [frontier,hf.interior_eq]
    exact ⟨h,hn⟩
  right
  rw [frontier,he.interior_eq]
  refine ⟨closure_mono inter_subset_left h,fun hy => hz.2 (.inr ⟨hy,?_⟩)⟩
  have hm := fence_left hw hr (hc z ⟨hy,hn⟩) (stereo_unit _)
    (fence_closed (closure_mono inter_subset_right h))
  exact hm.trans_lt (by linarith only [hw.2])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
