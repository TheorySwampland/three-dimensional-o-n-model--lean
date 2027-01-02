module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Drop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Retain the exact interior margin of the complete private word at the original grid spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (Grading mesh_pos)
open Network.Flow.Slot (scale Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open Acceleration.Support (Space toSingle)
open Acceleration.Start (includeCell drop)
open scoped Classical Topology

variable {κ A : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ) (D : Grading F m) (hu : u < 1/2) (hp : 1 ≤ F.protect)
    (θ : Wide) (Y : A → Mass F u)
local notation "r" => Subtype.val (scale F ℓ)

set_option maxHeartbeats 850000

def inside (m : ℕ) (u : ℝ) := ((m:ℝ) + u) / (width m : ℝ)

def slack (m : ℕ) (u : ℝ) := (1/2 - inside m u)/2

theorem inside_lt (m : ℕ) (hu : u < 1/2) : inside m u < 1/2 := by
  rw [inside,div_lt_iff₀ (mesh_pos m)]
  unfold width
  push_cast
  linarith only [hu]

theorem inside_nonneg (m : ℕ) (hu : 0 ≤ u) : 0 ≤ inside m u :=
  div_nonneg (add_nonneg (Nat.cast_nonneg _) hu) (mesh_pos m).le

theorem slack_pos (m : ℕ) (hu : u < 1/2) : 0 < slack m u :=
  half_pos (sub_pos.mpr (inside_lt m hu))

theorem word_room {δ : ℝ} (hu : u < 1/2) (hδ : δ ≤ slack m u) :
    r * inside m u + r * (1/2+δ) < r := by
  rw [← mul_add]
  refine mul_lt_of_lt_one_right (scale F ℓ).property ?_
  unfold slack at hδ
  linarith only [inside_lt m hu,hδ]

theorem packed_lt (hu : u < 1/2) :
    r * inside m u < r/2 := by
  rw [← mul_one_div]
  exact mul_lt_mul_of_pos_left (inside_lt m hu) (scale F ℓ).property

theorem edge (i : Grid m) :
    ‖Letter.Period.Magnetic.Report.center i‖ + (width m:ℝ)⁻¹*u ≤ inside m u := by
  rw [Letter.Period.Magnetic.Report.center,norm_point,← div_eq_inv_mul,← add_div,inside]
  exact div_le_div_of_nonneg_right (add_le_add (Critical.mem_box_norm.mp i.property) le_rfl)
    (mesh_pos m).le

def innerLayout (e : Fin n ↪ Grid m) :
    Layout F u (r*inside m u) n where
  center := (layout ℓ D hu e).center
  scale := (layout ℓ D hu e).scale
  small := (layout ℓ D hu e).small
  period := (layout ℓ D hu e).period
  inside i := by
    change ‖r • Letter.Period.Magnetic.Report.center (e i)‖ +
      r*(Letter.Period.Magnetic.Report.tile F m 0).val*u ≤ _
    rw [norm_smul_of_nonneg (scale F ℓ).property.le,mul_assoc,← mul_add,
      Letter.Period.Magnetic.Report.tile_zero]
    exact mul_le_mul_of_nonneg_left (edge (e i)) (scale F ℓ).property.le
  apart := (layout ℓ D hu e).apart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
