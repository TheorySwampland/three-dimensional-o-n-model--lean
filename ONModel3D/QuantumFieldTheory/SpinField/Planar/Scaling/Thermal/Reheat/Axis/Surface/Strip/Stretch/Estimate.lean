module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Stretch.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Stretch.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Positive
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch
import Mathlib.Tactic.Positivity

/-! Enlarge the exterior at one unchanged thermal face weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Stretch

open Planar.Recovery.Plane
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow
  (Active innerLabels outerLabels surface)
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four)
open Planar.Recovery.Plane.Balance.Optimize (D E F G copies twice)
open _root_.Matrix
open scoped Classical Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

variable (β : Length.Band)

open Filter StatisticalMechanics
open Planar.Recovery.Plane.Pressure.Thermal.Stretch (face_bound compare)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile (duration)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow

theorem outer_bound (d a b u v : ℕ+) (L g n : ℕ) [NeZero (2*L+2*g)]
    (H : Matrix (Active d L n) (Active d L n) ℝ) (hbu : b ≤ u) (hbv : b ≤ v) :
    let T := Tile.duration L g
    0 ≤ Balance.Optimize.price (outer β d a b b L g n) H ∧
      Balance.Optimize.price (outer β d a u v L g n) H ≤
        (‖Strip.Flat.layer β n T (2*d+2*a)‖^4)^(v.val-b.val) *
          (‖Strip.Flat.layer β n T (2*a)‖^4)^(u.val-b.val) * Balance.Optimize.price (outer β d a b b L g n) H := by
  let T := Tile.duration L g
  have hcircle := Strip.Board.Space.circle_profile β n T d a
  have hstrip := Strip.Board.Space.strip_profile β n T a
  have hgap := face_bound (P := outer β d a b b L g n) (Q := outer β d a b v L g n)
    2 (Strip.Board.Pillow.Tile.gapEnd β d a b L g n) hcircle.1 hcircle.2.1 H (show b.val ≤ v.val from hbv)
    (Strip.Board.Pillow.Tile.gap_sew β d a b b L g n) (Strip.Board.Pillow.Tile.gap_sew β d a b v L g n)
  have hband := face_bound (P := outer β d a b v L g n) (Q := outer β d a u v L g n)
    1 (Strip.Board.Pillow.Tile.bandEnd β d a v L g n) hstrip.1 hstrip.2.1 H (show b.val ≤ u.val from hbu)
    (Strip.Board.Pillow.Tile.band_sew β d a b v L g n) (Strip.Board.Pillow.Tile.band_sew β d a u v L g n)
  refine ⟨hgap.1,?_⟩
  calc
    _ ≤ (‖Strip.Flat.layer β n T (2*a)‖^4)^(u.val-b.val) *
        Balance.Optimize.price (outer β d a b v L g n) H := hband.2
    _ ≤ (‖Strip.Flat.layer β n T (2*a)‖^4)^(u.val-b.val) *
        ((‖Strip.Flat.layer β n T (2*d+2*a)‖^4)^(v.val-b.val) *
          Balance.Optimize.price (outer β d a b b L g n) H) :=
      mul_le_mul_of_nonneg_left hgap.2 (by positivity)
    _ = _ := by ac_rfl

theorem estimate {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (d a b u v T : ℕ+),
      R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
      R ≤ b → b.val ≤ C*R.val → R ≤ u → u.val ≤ C*R.val →
      R ≤ v → v.val ≤ C*R.val → R ≤ T → T.val ≤ C*R.val →
      b ≤ u → b ≤ v → ∀ᶠ n in atTop, ∀ L g : ℕ, T.val = 2*L+2*g →
      ∀ (h : Matrix (Active d L n) (Active d L n) ℝ) (X : ℝ),
        Balance.Optimize.price (inner β d a b b L g n) h *
          Balance.Optimize.price (outer β d a b b L g n) h⁻¹ ≤
          (Strip.Flat.Z β n T (2*d+2*a) (4*b))^2 * Real.exp X →
      ∀ a' c' : ℕ+,
        let W := Single.value β d a' b c' L g n h
        let Y := Balance.Optimize.price (outer β d a u v L g n) h⁻¹
        let budget := (Strip.Flat.Z β n T (2*d+2*a) (2*u+2*v))^2 * Real.exp (X+ε*R.val)
        W^4 * (‖Strip.Flat.layer β n T (2*d)‖^4)^(u.val-b.val) * Y ≤ budget ∧
        W^4 * Real.exp (8*d.val*((u.val-b.val : ℕ):ℝ)*T.val*Strip.Flat.pressure β) * Y ≤ budget := by
  filter_upwards [price_pair hC hε] with R hR β d a b u v T hd hd' ha ha' hb hb'
    hu hu' hv hv' hT hT' hbu hbv
  filter_upwards [hR β d a b u v T hd hd' ha ha' hb hb' hu hu' hv hv' hT hT' hbu hbv] with
    n hn L g ht h X hshort a' c'
  have : NeZero (2*L+2*g) := ⟨by rw [← ht]; exact T.pos.ne'⟩
  have hw := Single.four β d a' b c' L g n a b h
  have he := (outer_bound β d a b u v L g n h⁻¹ hbu hbv).2
  rw [show duration L g = T from Subtype.ext ht.symm] at he
  exact ⟨compare (by positivity) (by positivity) (by positivity) hw he hshort hn.1,
    compare (by positivity) (by positivity) (by positivity) hw he hshort hn.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Stretch
end
