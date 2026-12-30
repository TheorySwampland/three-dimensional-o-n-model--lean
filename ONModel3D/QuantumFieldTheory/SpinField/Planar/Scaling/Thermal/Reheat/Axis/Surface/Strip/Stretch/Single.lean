module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Stretch.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Single
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Band

/-! The weighted inner trace is the fourth power of the single-aperture value. -/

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

variable (d a b c : ℕ+) (L g n : ℕ)

def inner :=
  let e := innerLabels d a b c L n
  let S := surface (alternate d a) (alternate b c) four
  (Time.active (Strip.Board.Double.layer β S n) L g).submatrix (e.prodCongr e) (e.prodCongr e)

def outer :=
  let e := outerLabels d a b c L n
  let S := surface (alternate d a) (alternate b c) fourᶜ
  (Time.active (Strip.Board.Double.layer β S n) L g).submatrix (e.prodCongr e) (e.prodCongr e)

theorem inner_gram :
    let A := Joint.Four.inner β d a b c L g n
    inner β d a b c L g n = A*Aᵀ := (Joint.Four.inner_gram β d a b c L g n).symm

theorem outer_gram :
    let B := Joint.Four.outer β d a b c L g n
    outer β d a b c L g n = B*Bᵀ := (Joint.Four.outer_gram β d a b c L g n).symm

def Single.value (h : Matrix (Active d L n) (Active d L n) ℝ) : ℝ :=
  (Single.matrix β d a b c L g n * twice (twice h)).trace

open Equator.Loop.Time.Lower
open Planar.Recovery.Plane.Pressure.Thermal.Stretch (panel_trace_of_gram)

variable {X P : Type} [Fintype X] [Fintype P]

set_option synthInstance.maxSize 1024 in
private theorem panel_trace_classical (D : Double X) (L k n : ℕ)
    (e : P ≃ (Fin L → D.Ports n 1)) (w : Matrix P P ℝ) :
    let V := Duality.panel (Strip.Board.Double.layer β D n) (Layer.link (Strip.Board.Layer.legs β n) (Strip.Board.Double.diagonal β D n)) L k e w
    (V*Vᵀ).trace =
      (((Time.active (Strip.Board.Double.layer β D n) L (2*k+1)).submatrix (e.prodCongr e) (e.prodCongr e)) * (w ⊗ₖ w)).trace := by
  let H : Matrix (D.SpinTable n × D.SpinTable n) (D.SpinTable n × D.SpinTable n) ℝ :=
    Layer.link (Strip.Board.Layer.legs β n) (Strip.Board.Double.diagonal β D n)
  have hH : Balance.reflected (Strip.Board.Double.layer β D n) = Hᵀ*H :=
    Layer.reflected_layer (Strip.Board.Double.weight β D n) (Strip.Board.Layer.legs β n)
      (Strip.Board.Layer.openLegs β n (D.bind 1) (D.bind 0)) (Strip.Board.Double.diagonal β D n) (Strip.Board.Double.weight_eq β D n)
  exact panel_trace_of_gram (I := D.Ports n 1) (J := D.SpinTable n) (K := D.Ports n 0)
    (Strip.Board.Double.layer β D n) H L k e w hH

set_option synthInstance.maxSize 1024 in
theorem panel_trace [eqX : DecidableEq X] (D : Double X) (L k n : ℕ)
    (e : P ≃ (Fin L → D.Ports n 1)) (w : Matrix P P ℝ) :
    let V := Duality.panel (Strip.Board.Double.layer β D n) (Layer.link (Strip.Board.Layer.legs β n) (Strip.Board.Double.diagonal β D n)) L k e w
    (V*Vᵀ).trace =
      (((Time.active (Strip.Board.Double.layer β D n) L (2*k+1)).submatrix (e.prodCongr e) (e.prodCongr e)) * (w ⊗ₖ w)).trace := by
  rw [show eqX = Classical.typeDecidableEq X from Subsingleton.elim _ _]
  exact panel_trace_classical β D L k n e w

namespace Single

open Equator.Loop.Time.Lower.Duality (panel)
open Planar.Recovery.Plane.Pressure.Thermal.Stretch.Single (marks unpack unpack_marks fourth)
open Planar.Recovery.Plane.Balance.Heat.Board.Space (Rect)
open Strip.Board.Space (strip_cover)

variable (d a b c : ℕ+) (L g n : ℕ) [NeZero (2*L+2*g)]

local notation "I" => Active d L n

private theorem unpack_entry (u v : G I) (r t : Bool) :
    matrix β d a b c L g n (unpack I u r t) (unpack I v r t) =
      ∑ w : Rect n (2*L+2*g) d b,
        Strip.Board.Pillow.Tile.rectangle β (fun s => Balance.Heat.Board.Pillow.Tile.marks L g u v s r t) w := by
  refine (entry β d a b c L g n _ _).trans ?_
  let T := Balance.Heat.Board.Pillow.Tile.duration L g
  let p := marks d L g n (unpack I u r t) (unpack I v r t)
  refine (strip_cover β n T d b (p false) (p true)).trans ?_
  refine Finset.sum_congr (Finset.ext fun _ => ⟨fun _ => Finset.mem_univ _,
    fun _ => Finset.mem_univ _⟩) fun w _ => ?_
  simp only [p,unpack_marks,Strip.Board.Pillow.Tile.rectangle,Fintype.prod_bool,Bool.not_true,
    Bool.not_false,mul_assoc]
  rfl

theorem product (a' c' : ℕ+) (u v : G I) :
    inner β d a' b c' L g n u v =
      ∏ r, ∏ t, matrix β d a b c L g n (unpack I u r t) (unpack I v r t) := by
  refine (Strip.Board.Pillow.Tile.inner_entry β d a' b c' L g u v).trans ?_
  refine (Strip.Board.Pillow.Tile.sum_interior β (b := b) (Balance.Heat.Board.Pillow.Tile.marks L g u v)).trans ?_
  exact Finset.prod_congr rfl fun r _ =>
    Finset.prod_congr rfl fun t _ => (unpack_entry β d a b c L g n u v r t).symm

theorem four (a' c' : ℕ+) (h : Matrix I I ℝ) :
    Balance.Optimize.price (inner β d a' b c' L g n) h =
      value β d a b c L g n h ^ 4 :=
  fourth _ _ (product β d a b c L g n a' c') h

variable (k : ℕ)

omit [NeZero (2*L+2*g)] in
theorem value_panel (h : Matrix I I ℝ) :
    let S := Defect.Cell.board d a b c false
    let e := Defect.Cell.faces d a b c false L n
    let V := panel (Strip.Board.Double.layer β S n) (Layer.link (Strip.Board.Layer.legs β n) (Strip.Board.Double.diagonal β S n)) L k e (twice h)
    value β d a b c L (2*k+1) n h = (V * Vᵀ).trace :=
  (panel_trace β (Defect.Cell.board d a b c false) L k n
    (Defect.Cell.faces d a b c false L n) (twice h)).symm

end Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Stretch
end
