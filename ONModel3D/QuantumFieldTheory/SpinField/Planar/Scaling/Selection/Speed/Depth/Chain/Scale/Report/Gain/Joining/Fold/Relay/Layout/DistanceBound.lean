module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Distance
import Mathlib.Tactic.Linarith

/-! The original lattice center of a leg can differ from its placed
site. Retain this error explicitly to allow the parent lattice and
the translated subcell centers on the same geometry. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Reference
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open QFTInfra.Foundation (Point radius)

def Near (L : ℕ) (p : Site) (ρ r : Spacing) (x : Point 2) (z : Site) :=
  dist z (center 0 L (point p r x)) ≤ ρ.val*r.val*width L

namespace Near

variable {L : ℕ} {p z u : Site} {ρ r : Spacing} {x y : Point 2}

theorem upper (h : Near L p ρ r x z) :
    dist z (center 0 L p) ≤ (ρ.val*r.val + 1 + r.val*‖x‖)*width L := by
  have he := dist_triangle z (center 0 L (point p r x)) (center 0 L p)
  rw [Block.center_dist] at he
  unfold Near at h
  linarith only [h,he,mul_le_mul_of_nonneg_right (point_upper p r x)
    (Nat.cast_nonneg (α := ℝ) (width L))]

theorem lower (h : Near L p ρ r x z) :
    r.val*‖x‖*width L ≤ dist (center 0 L p) z + (ρ.val*r.val + 1)*width L := by
  have he := dist_triangle (center 0 L (point p r x)) z (center 0 L p)
  rw [Block.center_dist,dist_comm _ z,dist_comm z (center 0 L p)] at he
  unfold Near at h
  linarith only [h,he,mul_le_mul_of_nonneg_right (point_lower p r x)
    (Nat.cast_nonneg (α := ℝ) (width L))]

theorem pair (h : Near L p ρ r x z) (g : Near L p ρ r y u) :
    r.val*dist x y*width L ≤ dist z u + 2*(ρ.val*r.val + 1)*width L := by
  have he := dist_triangle (center 0 L (point p r x)) z (center 0 L (point p r y))
  have hf := dist_triangle z u (center 0 L (point p r y))
  rw [Block.center_dist,← dist_eq_norm,dist_comm _ z] at he
  unfold Near at h g
  linarith only [h,g,he,hf,mul_le_mul_of_nonneg_right (point_pair p r x y)
    (Nat.cast_nonneg (α := ℝ) (width L))]

end Near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
