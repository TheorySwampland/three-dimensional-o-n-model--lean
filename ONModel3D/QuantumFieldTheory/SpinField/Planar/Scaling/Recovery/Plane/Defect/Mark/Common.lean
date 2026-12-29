module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.One.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Four.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Four.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Chess.Moment

/-! The same real local function gives the trace of a power of
the large exterior and the trace of the corresponding power of
the four-hole exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Matrix Balance.Heat.Board
open Balance.Heat.Board.Pillow (Active surface outerLabels)
open Balance.Optimize (D E F G twice copies)
open Pressure.Thermal.Pillow (alternate four)
open Scaling.Equator.Loop.Time.Light
open scoped Classical Kronecker

set_option synthInstance.maxSize 2048

section Single

variable (d a u c : ℕ+) (L k n : ℕ)

local notation "W" => Cell.split d a
local notation "H" => Cell.split u c
local notation "I" => Active d L n
local notation "E₁" => Cell.tiles true

def large (h : Matrix I I ℝ) :=
  gram (Cell.board d a u c true) L k n (Cell.faces d a u c true L n) (twice h)

def small (h : Matrix I I ℝ) :=
  gram (surface (alternate d a) (alternate u c) fourᶜ) L k n
    (outerLabels d a u c L n) (twice (twice (twice h)))

variable (A : ℕ+)
local notation "TS" => A * span L k

private theorem single_price (z : Record I A) :
    let e := Cell.faces d a u c true L n
    (∑ v : Pillow.Pieces W H E₁ n (TS).val,
      ∏ i, Pillow.weight W H E₁ (stack A (span L k) (fun j => word L k e (z j))) v i) =
    ∑ v : Pillow.Pieces W H E₁ n (TS).val, singleBase d a u c (S := TS) v *
      fill (signs d L k n A z) (singleEnds d a u c v) :=
  Finset.sum_congr rfl fun v _ => single_weight d a u c L k n A z v

set_option maxHeartbeats 1000000 in
theorem single_power (h : Matrix I I ℝ) :
    ((large d a u c L k n h)^A.val).trace =
      ∑ v : Pillow.Pieces W H E₁ n (TS).val,
        singleBase d a u c (S := TS) v * payment d L k n A h (singleEnds d a u c v) := by
  let e := Cell.faces d a u c true L n
  refine (surface_power W H E₁ L k n e (twice h) A).trans ?_
  change (∑ z : Record I A, fee h z *
    ∑ v : Pillow.Pieces W H E₁ n (TS).val,
      ∏ i, Pillow.weight W H E₁ (stack A (span L k) (fun j => word L k e (z j))) v i) = _
  conv_lhs =>
    arg 2
    ext z
    erw [single_price d a u c L k n A z,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold payment
  erw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _

end Single

section Compare

variable {d a u c S : ℕ+} {n k : ℕ} (D : Axis k d a) (U : Axis k u c)

theorem small_total (h : Ends n S d u → ℝ) :
    (Defect.Chess.double n S).total (Slab.Chess.square (localMark D U h)) =
      Complex.ofReal (∑ y : Pillow.Tile.Outer n S.val d a u c, supplied h y) := by
  rw [← grid_total]
  exact whole_total n S (alternate d a) (alternate u c) D.square_length U.square_length
    ((k+1+D.pad.val : ℕ) : ZMod (2*(k+1))) ((k+1+U.pad.val : ℕ) : ZMod (2*(k+1)))
      _ _ (small_mark D U h)

include D U in
set_option maxHeartbeats 1200000 in
theorem marks (j L l n : ℕ) {A C : ℕ+}
    (hx : d.val + A.val = 2*2^j*(k+1)) (hy : u.val + C.val = 2*2^j*(k+1))
    (h : Matrix (Active d L n) (Active d L n) ℝ) :
    Defect.Chess.Marks n j k (span L l)
      (large d A u C L l n h) (small d a u c L l n h) := by
  intro p
  let f : Ends n (p * span L l) d u → ℝ := payment d L l n p h
  refine ⟨localMark D U f,?_,?_⟩
  · exact (large_total D U hx hy f).trans
      (congrArg Complex.ofReal (single_power d A u C L l n p h).symm)
  · exact (small_total D U f).trans
      (congrArg Complex.ofReal (four_power d a u c L l n p h).symm)

end Compare
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
