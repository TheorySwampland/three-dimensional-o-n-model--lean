module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Reserve a second admissible loss once the terminal width has been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote

open Network Network.Flow Network.Flow.Mark
open Spherical.Mixed.Magnetic (mark mark_pos)
open Spherical.Mixed.Pocket (surface)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Arm (width)
open scoped Classical

variable {κ : Type} {F : Frame κ} {o : F.Tables} {ξ : ℝ}


def margin (ξ : ℝ) := if 0 < ξ then ξ else 1

theorem margin_pos (ξ : ℝ) : 0 < margin ξ := by
  unfold margin
  split
  · assumption
  · exact one_pos

def fineLoss (F : Frame κ) (ξ : ℝ) := min (loss F) (margin ξ / 65536)

theorem fineLoss_pos (F : Frame κ) (ξ : ℝ) : 0 < fineLoss F ξ :=
  lt_min (loss_pos F) (div_pos (margin_pos ξ) (by norm_num))

theorem fineLoss_half (F : Frame κ) (hξ : 0 < ξ) : fineLoss F ξ ≤ ξ / 65536 := by
  have h : fineLoss F ξ ≤ margin ξ / 65536 := min_le_right ..
  rw [margin,ite_eq_left hξ] at h
  exact h

theorem fineLoss_le (F : Frame κ) (hξ : 0 < ξ) : 32^3 * fineLoss F ξ ≤ ξ := by
  linarith only [fineLoss_half F hξ,hξ]

def narrow (F : Frame κ) (b : Book κ) (ξ : ℝ) :=
  min (level F b) (min (margin ξ / 2)
    (small (fineLoss F ξ) (surface (Spherical.Mixed.Magnetic.width F b))))

theorem narrow_pos (F : Frame κ) (b : Book κ) (ξ : ℝ) : 0 < narrow F b ξ :=
  lt_min (level_pos F b) (lt_min (div_pos (margin_pos ξ) two_pos)
    (positive (fineLoss_pos F ξ) _))

def thin (F : Frame κ) (b : Book κ) (ξ : ℝ) : Wide :=
  ⟨narrow F b ξ,(narrow_pos F b ξ).le,
    (min_le_left ..).trans ((min_le_left ..).trans (by norm_num))⟩

theorem thin_le (F : Frame κ) (b : Book κ) (ξ : ℝ) :
    (thin F b ξ).val ≤ (chosen F b).val := min_le_left ..

theorem thin_half (F : Frame κ) (b : Book κ) (hξ : 0 < ξ) :
    (thin F b ξ).val ≤ ξ / 2 := by
  have h : (thin F b ξ).val ≤ margin ξ / 2 :=
    (min_le_right ..).trans (min_le_left ..)
  rw [margin,ite_eq_left hξ] at h
  exact h

theorem thin_affordable (F : Frame κ) (b : Book κ) (hξ : 0 < ξ) :
    (thin F b ξ).val + fineLoss F ξ ≤ ξ := by
  linarith only [thin_half F b hξ,fineLoss_le F hξ,hξ]

theorem thin_small (F : Frame κ) (b : Book κ) (ξ : ℝ) :
    (thin F b ξ).val * surface (Spherical.Mixed.Magnetic.width F b) ≤ fineLoss F ξ := by
  rcases le_total (surface (Spherical.Mixed.Magnetic.width F b)) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (narrow_pos F b ξ).le h).trans (fineLoss_pos F ξ).le
  exact (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_right ..)) h).trans
    (safe (fineLoss_pos F ξ) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote
end
