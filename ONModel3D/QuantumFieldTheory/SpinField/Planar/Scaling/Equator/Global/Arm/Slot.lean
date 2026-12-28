module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Tip
import Mathlib.Tactic.Linarith

/-! # Straight contact after tip truncation and opening a slot

At every lattice radius the difference from a sum of four separated
mutual informations is bounded by two tip charges and one slot charge.
The latter concerns only the retained wings and the missing part of the
disk, with the two half disks as conditioning regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot

open MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

def seamCost (S : Finset Sweep.Site → ℝ) (r v w l ε : ℝ) :=
  charge S (seam r ε) (keep r ε) (left r v l ∪ right r w l)

def error (S : Finset Sweep.Site → ℝ) (r v w l ε : ℝ) :=
  firstCost S r v w l + lastCost S r v w l + seamCost S r v w l ε

theorem clipped_error (hs : Submodular S) (r v w l ε : ℝ) :
    |clipped S r v w l - trial S r v w l ε| ≤ seamCost S r v w l ε := by
  have h := remove hs (window_left r v l) (window_keep r ε)
    (window_right r w l) (window_seam r ε) (seam_disjoint ..)
  rw [keep_seam] at h
  exact h

theorem contact_error (hs : Submodular S) (hr : 0 < r) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (l ε : ℝ) :
    |contact S r (v*r) (w*r) - trial S r v w l ε| ≤ error S r v w l ε := by
  have h := abs_sub_le (contact S r (v*r) (w*r)) (clipped S r v w l) (trial S r v w l ε)
  rw [contact_split,abs_of_nonneg (add_nonneg (first_nonneg hs hr hv hw)
    (last_nonneg hs hr hv hw))] at h
  exact h.trans (add_le_add le_rfl (clipped_error hs ..))

theorem contact_le (hs : StripEntropy S b) (hr : 0 < r) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (he : 0 < ε) (hl : ε ≤ l) :
    contact S r (v*r) (w*r) ≤ mutualCost S (A r v l ε) (B r w l ε) + error S r v w l ε := by
  have hb := (abs_le.mp (contact_error hs.submod hr hv hw l ε)).2
  linarith only [hb, trial_le hs hr hv hw he hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot
end
