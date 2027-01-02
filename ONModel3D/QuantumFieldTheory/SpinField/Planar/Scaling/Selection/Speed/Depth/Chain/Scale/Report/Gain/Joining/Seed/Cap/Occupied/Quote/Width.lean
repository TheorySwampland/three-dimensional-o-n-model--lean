module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fix a positive loss and an upper width before the original table is transported. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote

open Network Network.Flow Network.Flow.Mark
open Spherical.Mixed.Magnetic (mark mark_pos)
open Spherical.Mixed.Pocket (surface)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Arm (width)
open scoped Classical

variable {κ : Type} {F : Frame κ} {o : F.Tables} {a : ℝ}


def small (a b : ℝ) := a / (1 + |b|)

theorem positive (ha : 0 < a) (b : ℝ) : 0 < small a b :=
  div_pos ha (by positivity)

theorem safe (ha : 0 < a) (b : ℝ) : small a b * b ≤ a := by
  refine (mul_le_mul_of_nonneg_left
    ((le_abs_self b).trans (le_add_of_nonneg_left zero_le_one)) (positive ha b).le).trans_eq ?_
  exact div_mul_cancel₀ _ (by positivity)

def loss (F : Frame κ) := min (1/327680) (small 1 (width F 24))

theorem loss_pos (F : Frame κ) : 0 < loss F := lt_min (by norm_num) (positive one_pos _)

theorem loss_small (F : Frame κ) : loss F * width F 24 ≤ 1 := by
  rcases le_total (width F 24) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (loss_pos F).le h).trans zero_le_one
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h).trans (safe one_pos _)

def level (F : Frame κ) (b : Book κ) :=
  min (1/100) (small (loss F) (surface (Spherical.Mixed.Magnetic.width F b)))

theorem level_pos (F : Frame κ) (b : Book κ) : 0 < level F b :=
  lt_min (by norm_num) (positive (loss_pos F) _)

def chosen (F : Frame κ) (b : Book κ) : Wide :=
  ⟨level F b,(level_pos F b).le,(min_le_left ..).trans (by norm_num)⟩

theorem chosen_small (F : Frame κ) (b : Book κ) :
    (chosen F b).val * surface (Spherical.Mixed.Magnetic.width F b) ≤ loss F := by
  rcases le_total (surface (Spherical.Mixed.Magnetic.width F b)) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (level_pos F b).le h).trans (loss_pos F).le
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h).trans (safe (loss_pos F) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote
end
