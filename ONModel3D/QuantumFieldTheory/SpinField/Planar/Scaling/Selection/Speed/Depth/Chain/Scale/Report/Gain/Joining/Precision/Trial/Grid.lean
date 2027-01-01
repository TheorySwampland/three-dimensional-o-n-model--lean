module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Dilation
import Mathlib.Tactic.Linarith

/-! Use the uncompressed spacing in every occupied child,
including those on the edge of the full private word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center site site_inj Grading mesh_pos center_gap)
open Network.Flow.Slot (scale scale_lattice scale_le_one Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ)
local notation "r" => Subtype.val (scale F ℓ)

theorem on_grid (hu : u < 1/2) (i : Grid m) :
    ‖Letter.Period.Magnetic.Report.center i‖ + (width m:ℝ)⁻¹*u ≤ 1/2 := by
  rw [Letter.Period.Magnetic.Report.center,norm_point,← div_eq_inv_mul,← add_div,div_le_iff₀ (mesh_pos m)]
  have hx := Critical.mem_box_norm.mp i.property
  unfold width
  push_cast
  linarith only [hx,hu]

def layer (D : Grading F m) (hu : u < 1/2) (e : Fin n ↪ Grid m) :
    Layout F u (1/2) n where
  center i := Letter.Period.Magnetic.Report.center (e i)
  scale _ := Letter.Period.Magnetic.Report.tile F m 0
  small _ := by
    rw [Letter.Period.Magnetic.Report.tile_zero]
    exact D.fine.trans D.small
  period _ := D.tuned 0
  inside i := by rw [Letter.Period.Magnetic.Report.tile_zero]; exact on_grid hu (e i)
  apart i j hij := by
    rw [Letter.Period.Magnetic.Report.tile_zero,center_gap,← mul_add]
    refine le_trans ?_ (gap_lower (e i) (e j) (e.injective.ne hij.symm))
    exact mul_le_of_le_one_right (inv_pos.mpr (mesh_pos m)).le (by linarith only [hu])

def layout (D : Grading F m) (hu : u < 1/2) (e : Fin n ↪ Grid m) :
    Layout F u (r/2) n where
  center := (dilate ℓ (layer D hu e)).center
  scale := (dilate ℓ (layer D hu e)).scale
  small := (dilate ℓ (layer D hu e)).small
  period := (dilate ℓ (layer D hu e)).period
  inside i := ((dilate ℓ (layer D hu e)).inside i).trans_eq (mul_one_div _ _)
  apart := (dilate ℓ (layer D hu e)).apart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
