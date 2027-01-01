module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Bracket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Power
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith

/-! Transfer the angular tests to the placed plane for disks, unions, intersections and short sweeps. -/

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

open Bow (upper lower)

theorem fitting (ht : θ ∈ belt) (hr : r ∈ widths)
    (h : ∀ z : ℂ, ¬Shade d s r w (stereo (orbit (θ,r) • z)) →
      (z ∈ E ↔ model e r a s u (stereo (orbit (θ,r) • z)))) :
    Fits e d s a u r w (view θ r E) := by
  have hp := (orbit_pos (z := (θ,r)) ⟨ht,hr⟩).ne'
  intro z hz
  let y := (orbit (θ,r))⁻¹ • z
  have hy : orbit (θ,r) • y = z := smul_inv_smul₀ hp z
  have he := h y (by rwa [hy])
  rw [hy] at he
  rw [view,← preimage_smul_inv₀ hp,mem_preimage]
  exact he

theorem cap_test (θ r d s : ℝ) (z : ℂ) :
    z ∈ Bow.cap (θ,r) d s ↔ cos r < altitude d s (stereo (orbit (θ,r) • z)) := by
  rw [Bow.Shoulder.height_eq]
  rfl

theorem join (ht : θ ∈ belt) (hr : r ∈ widths) (d s u w : ℝ) :
    Fits true d s d u r w (view θ r (Bow.join (θ,r) d (s-u) (s+u))) := by
  apply fitting ht hr
  intro z _
  rw [Bow.join,mem_union,cap_test,cap_test,or_comm]
  rfl

theorem meet (ht : θ ∈ belt) (hr : r ∈ widths) (d s u w : ℝ) :
    Fits false d s d u r w
      (view θ r (Bow.cap (θ,r) d (s-u) ∩ Bow.cap (θ,r) d (s+u))) := by
  apply fitting ht hr
  intro z _
  rw [mem_inter_iff,cap_test,cap_test,and_comm]
  rfl

theorem sweep (ht : θ ∈ belt) (hr : r ∈ widths) (hw : w ∈ tiny) (hd : 0 ≤ sin d)
    (hu : u ∈ Icc 0 w) (s : ℝ) :
    Fits true d s d u r w (view θ r (upper (θ,r) d (s-u) (s+u))) ∧
    Fits false d s d u r w (view θ r (lower (θ,r) d (s-u) (s+u))) := by
  have hh : s-u ≤ s+u := by linarith only [hu.1]
  constructor
  · apply fitting ht hr
    intro z hz
    change (∃ v ∈ Icc (s-u) (s+u), z ∈ Bow.cap (θ,r) d v) ↔ _
    constructor
    · rintro ⟨v,hv,h⟩
      exact (bracket hw (stereo_unit _) hd hu hv hz).1 ((cap_test ..).mp h)
    intro h
    rcases (show cos r < altitude d (s+u) (stereo (orbit (θ,r) • z)) ∨
        cos r < altitude d (s-u) (stereo (orbit (θ,r) • z)) from h) with ha|ha
    · exact ⟨s+u,right_mem_Icc.mpr hh,(cap_test ..).mpr ha⟩
    exact ⟨s-u,left_mem_Icc.mpr hh,(cap_test ..).mpr ha⟩
  apply fitting ht hr
  intro z hz
  change (∀ v ∈ Icc (s-u) (s+u), z ∈ Bow.cap (θ,r) d v) ↔ _
  constructor
  · intro h
    change _ ∧ _
    exact ⟨(cap_test ..).mp (h _ (right_mem_Icc.mpr hh)),
      (cap_test ..).mp (h _ (left_mem_Icc.mpr hh))⟩
  intro h v hv
  exact (cap_test ..).mpr ((bracket hw (stereo_unit _) hd hu hv hz).2 h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
