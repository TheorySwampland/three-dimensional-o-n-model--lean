module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Install
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A separated spherical cap stays outside the deletion box in the microscopic coordinates, even if its Euclidean support is unbounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

variable {μ : FieldLaw 2} {Z : Finset Site} {m N : ℕ} {i : Site}

open Spherical.Atlas
variable {s : Resolution} {z x : Point 2} {i : Fin (s.count m)} {d : Spacing} {c ε : ℝ}

theorem embed_dist (x z : Point 2) : dist (embed x) (embed z) ≤ 2 * ‖x-z‖ := by
  rw [embed,embed,chart_dist,sub_sub_sub_cancel_right]
  have hu := (mul_le_of_le_one_left (unit_pos (z-origin)).le (unit_le (x-origin))).trans (unit_le _)
  have he := Real.sqrt_le_sqrt hu
  rw [Real.sqrt_one] at he
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) he).trans
    (Collision.Ring.radius_le_two_norm _)

def Clear (s : Resolution) (m : ℕ) (i : Fin (s.count m)) (d : Spacing) (z : Point 2) :=
  s.room m + 2 * margin m / d.val ≤ dist (s.center m i) (embed z)

theorem Clear.outside (h : Clear s m i d z) (hx : x ∈ s.cap m i) :
    d.val • (x-z) ∈ Recovery.Smooth.Exterior.outside (margin m) := by
  have hh := h.trans (dist_triangle (s.center m i) (embed x) (embed z))
  have hl : dist (s.center m i) (embed x) < s.room m := (dist_comm ..).trans_lt hx
  have he : 2*(margin m:ℝ)/d.val ≤ 2*‖x-z‖ := by
    linarith only [hh,hl,embed_dist x z]
  rw [div_le_iff₀ d.property] at he
  change (margin m:ℝ) ≤ ‖d.val • (x-z)‖
  rw [norm_smul,Real.norm_of_nonneg d.property.le]
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
