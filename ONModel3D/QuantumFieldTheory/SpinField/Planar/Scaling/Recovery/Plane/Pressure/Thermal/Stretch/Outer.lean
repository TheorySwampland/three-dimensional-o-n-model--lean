module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Profile
import Mathlib.Tactic.Positivity

/-! Enlarge the complementary board first in the two gaps and then in
the two bands, preserving the same physical weight. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch

open Balance.Heat.Board Balance.Heat.Board.Pillow
open Scaling.Equator.Loop.Time.Light.Slab
open _root_.Matrix
open scoped Classical Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048 in
theorem outer_bound (d a b u v : ℕ+) (L g n : ℕ) [NeZero (2*L+2*g)]
    (H : Matrix (Active d L n) (Active d L n) ℝ) (hbu : b ≤ u) (hbv : b ≤ v) :
    let T := Tile.duration L g
    0 ≤ Balance.Optimize.price (outer d a b b L g n) H ∧
      Balance.Optimize.price (outer d a u v L g n) H ≤
        (‖Flat.layer n T (2*d+2*a)‖^4)^(v.val-b.val) *
          (‖Flat.layer n T (2*a)‖^4)^(u.val-b.val) * Balance.Optimize.price (outer d a b b L g n) H := by
  let T := Tile.duration L g
  have hcircle := Space.circle_profile n T d a
  have hstrip := Space.strip_profile n T a
  have hgap := face_bound (P := outer d a b b L g n) (Q := outer d a b v L g n)
    2 (Tile.gapEnd d a b L g n) hcircle.1 hcircle.2.1 H (show b.val ≤ v.val from hbv)
    (Tile.gap_sew d a b b L g n) (Tile.gap_sew d a b v L g n)
  have hband := face_bound (P := outer d a b v L g n) (Q := outer d a u v L g n)
    1 (Tile.bandEnd d a v L g n) hstrip.1 hstrip.2.1 H (show b.val ≤ u.val from hbu)
    (Tile.band_sew d a b v L g n) (Tile.band_sew d a u v L g n)
  refine ⟨hgap.1,?_⟩
  calc
    _ ≤ (‖Flat.layer n T (2*a)‖^4)^(u.val-b.val) *
        Balance.Optimize.price (outer d a b v L g n) H := hband.2
    _ ≤ (‖Flat.layer n T (2*a)‖^4)^(u.val-b.val) *
        ((‖Flat.layer n T (2*d+2*a)‖^4)^(v.val-b.val) *
          Balance.Optimize.price (outer d a b b L g n) H) :=
      mul_le_mul_of_nonneg_left hgap.2 (by positivity)
    _ = _ := by ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch
end
