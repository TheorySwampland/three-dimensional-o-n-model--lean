module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Single.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Panel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Separate

/-! The same active matrix is read at each of the four inner apertures.
The unused widths of the single-aperture board need not match the
separation chosen in the four-aperture board. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch

open Balance.Heat.Board
open Balance.Heat.Board.Pillow (Active surface innerLabels outerLabels)
open Thermal.Pillow (alternate four)
open Balance.Optimize (D E F G copies twice)
open _root_.Matrix
open scoped Classical Kronecker

set_option synthInstance.maxSize 1024

namespace Single

open Balance.Heat.Board.Pillow (pick)
open Scaling.Equator.Loop.Time.Lower.Duality (panel)
open Space

variable (d a b c : ℕ+) (L g n : ℕ) [NeZero (2*L+2*g)]

local notation "I" => Active d L n

omit [NeZero (2*L+2*g)] in
theorem unpack_marks (u v : G I) (r t s : Bool) :
    marks d L g n (unpack I u r t) (unpack I v r t) s =
      Balance.Heat.Board.Pillow.Tile.marks L g u v (!s) r t := by
  cases s <;> rfl

private theorem unpack_entry (u v : G I) (r t : Bool) :
    matrix d a b c L g n (unpack I u r t) (unpack I v r t) =
      ∑ w : Rect n (2*L+2*g) d b,
        Balance.Heat.Board.Pillow.Tile.rectangle (fun s => Balance.Heat.Board.Pillow.Tile.marks L g u v s r t) w := by
  refine (entry d a b c L g n _ _).trans ?_
  let T := Balance.Heat.Board.Pillow.Tile.duration L g
  let p := marks d L g n (unpack I u r t) (unpack I v r t)
  refine (strip_cover n T d b (p false) (p true)).trans ?_
  refine Finset.sum_congr (Finset.ext fun _ => ⟨fun _ => Finset.mem_univ _,
    fun _ => Finset.mem_univ _⟩) fun w _ => ?_
  simp only [p,unpack_marks,Balance.Heat.Board.Pillow.Tile.rectangle,Fintype.prod_bool,Bool.not_true,
    Bool.not_false,mul_assoc]
  rfl

theorem product (a' c' : ℕ+) (u v : G I) :
    inner d a' b c' L g n u v =
      ∏ r, ∏ t, matrix d a b c L g n (unpack I u r t) (unpack I v r t) := by
  refine (Balance.Heat.Board.Pillow.Tile.inner_entry d a' b c' L g u v).trans ?_
  refine (Balance.Heat.Board.Pillow.Tile.sum_interior (b := b) (Balance.Heat.Board.Pillow.Tile.marks L g u v)).trans ?_
  exact Finset.prod_congr rfl fun r _ =>
    Finset.prod_congr rfl fun t _ => (unpack_entry d a b c L g n u v r t).symm

theorem four (a' c' : ℕ+) (h : Matrix I I ℝ) :
    Balance.Optimize.price (inner d a' b c' L g n) h =
      value d a b c L g n h ^ 4 :=
  fourth _ _ (product d a b c L g n a' c') h

variable (k : ℕ)

omit [NeZero (2*L+2*g)] in
theorem value_panel (h : Matrix I I ℝ) :
    let S := Defect.Cell.board d a b c false
    let e := Defect.Cell.faces d a b c false L n
    let V := panel (S.layer n) (Layer.link (Layer.legs n) (S.diagonal n)) L k e (twice h)
    value d a b c L (2*k+1) n h = (V * Vᵀ).trace :=
  (panel_trace (Defect.Cell.board d a b c false) L k n
    (Defect.Cell.faces d a b c false L n) (twice h)).symm

end Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch
end
