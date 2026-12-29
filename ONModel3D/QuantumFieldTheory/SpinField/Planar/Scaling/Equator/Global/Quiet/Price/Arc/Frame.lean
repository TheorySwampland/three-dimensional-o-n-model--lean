module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Information
import Mathlib.Tactic.Linarith

/-! Two equal angular extensions of a circular base centered on the
vertical axis. Their conditional information is the original twin charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price.Arc

open Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop

def firstPatch (d r h u : ℝ) := region d r (π/2-u-h) (π/2+u)
def lastPatch (d r h u : ℝ) := region d r (π/2-u) (π/2+u+h)

def first (d r h u : ℝ) := firstPatch d r h u \ lastPatch d r h u
def base (d r h u : ℝ) := firstPatch d r h u ∩ lastPatch d r h u
def last (d r h u : ℝ) := lastPatch d r h u \ firstPatch d r h u

variable {d r h u : ℝ}

theorem first_window (d r h u : ℝ) : Sweep.Window (first d r h u) :=
  (window ..).sdiff (window ..)

theorem base_window (d r h u : ℝ) : Sweep.Window (base d r h u) :=
  (window ..).inter (window ..)

theorem last_window (d r h u : ℝ) : Sweep.Window (last d r h u) :=
  (window ..).sdiff (window ..)

theorem base_eq (hg : Gap d r) (hh : 0 ≤ h) (hu : 0 ≤ u) (hw : h+u ≤ 3*π/4) :
    base d r h u = region d r (π/2-u) (π/2+u) :=
  hg.inter (sub_le_self _ hh) (by linarith only [hu]) (le_add_of_nonneg_right hh)
    (by linarith only [hw])

theorem radial_bounds {a b : ℝ} {z : ℂ} (hd : 0 < d) (hz : z ∈ region d r a b) :
    d-r < ‖z‖ ∧ ‖z‖ < d+r := by
  obtain ⟨θ,_,ht⟩ := ArcLoop.mem.mp hz
  rw [dist_eq_norm] at ht
  have he := (abs_norm_sub_norm_le z (orbit d θ)).trans_lt ht
  rw [orbit_norm hd,abs_lt] at he
  exact ⟨by linarith only [he.1],by linarith only [he.2]⟩

theorem charge_eq (S : Finset Sweep.Site → ℝ) (hg : Gap d r) (hh : 0 ≤ h)
    (hu : 0 ≤ u) (hw : h+u ≤ 3*π/4) :
    Arm.Slot.charge S (first d r h u) (base d r h u) (last d r h u) =
      Loop.Lattice.charge S d r h (2*u) h := by
  have h₁ : first d r h u ∪ base d r h u = firstPatch d r h u := by
    unfold first base
    exact sdiff_union_inter ..
  have h₂ : base d r h u ∪ last d r h u = lastPatch d r h u := by
    rw [union_comm,base,inter_comm,last]
    exact sdiff_union_inter ..
  have h₃ : first d r h u ∪ base d r h u ∪ last d r h u =
      region d r (π/2-u-h) (π/2+u+h) := by
    rw [union_assoc,h₂,first,sdiff_union_self,firstPatch,lastPatch]
    exact overlap_union d r (sub_le_self _ hh) (by linarith only [hu]) (le_add_of_nonneg_right hh)
  rw [Arm.Slot.charge_eq S (first_window ..) (base_window ..) (last_window ..),h₃,h₁,h₂,
    base_eq hg hh hu hw,firstPatch,lastPatch]
  rw [Loop.Lattice.charge_eq S hg hh (mul_nonneg (by norm_num) hu) hh (by linarith only [hw])]
  simp only [entropy_eq,show π/2+u-(π/2-u-h) = h+2*u by ring,
    show π/2+u+h-(π/2-u) = 2*u+h by ring,show π/2+u-(π/2-u) = 2*u by ring,
    show π/2+u+h-(π/2-u-h) = h+2*u+h by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price.Arc
end
