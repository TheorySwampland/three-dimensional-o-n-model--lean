module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Total
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.One.Factor.Basic
import Mathlib.Logic.Equiv.Prod

/-! The single marked rectangle integrates to the product of the three retained pieces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark

open Equator.Loop.Time.Light
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Space (Rect Line Label vertical horizontal endpoint)
open Strip.Board.Space (inside body cover idle join cylinder line_product)
open scoped Classical

variable (β : Length.Band)

open Planar.Recovery.Plane.Defect
open Planar.Recovery.Plane.Defect.Mark
  (All PairRow Ends singleEnds singleGrid xPart yPart cornerPart full_product Axis whole)
open Planar.Recovery.Plane.Pressure.Thermal
open Strip.Board.Space (join_comm)

set_option synthInstance.maxSize 2048

theorem whole_total {N : ℕ+} (n : ℕ) (S : ℕ+) (W H : ZMod N.val → ℕ+) {m k : ℕ}
    [NeZero m] (hx : (Joint.length W).val = m*(k+1))
    (hy : (Joint.length H).val = m*(k+1))
    (o p : ZMod (m*(k+1))) (F : Slab.Chess.Mark (PairRow n S) k k m m)
    (g : All W H n S → ℝ)
    (he : ∀ x, Slab.Chess.read F x = Complex.ofReal (g (whole n S W H hx hy o p x))) :
    (Defect.Chess.double β n S).total F =
      Complex.ofReal (∑ v, full β v * g v) := by
  rw [Slab.Chess.Model.total,Complex.ofReal_sum]
  refine Fintype.sum_equiv (whole n S W H hx hy o p) _ _ fun x => ?_
  rw [Complex.ofReal_mul,he,whole_path β n S W H hx hy o p]

variable (d a u c : ℕ+) {n : ℕ} {S : ℕ+}

local notation "W" => Cell.split d a
local notation "H" => Cell.split u c
local notation "E" => Cell.tiles true

def singleBase (v : Pillow.Pieces W H E n S.val) : ℝ :=
  body β (v xPart) * body β (v yPart) * body β (v cornerPart) *
    (join β (horizontal (v xPart) true) (horizontal (v cornerPart) false) *
      join β (horizontal (v cornerPart) true) (horizontal (v xPart) false)) *
    (join β (vertical (v yPart) true) (vertical (v cornerPart) false) *
      join β (vertical (v cornerPart) true) (vertical (v yPart) false))

set_option maxHeartbeats 1000000 in
theorem single_full (v : All W H n S) :
    let U : Pillow.Pieces W H E n S.val := fun i => v i.val
    full β v = singleBase β d a u c (S := S) U * removed β (v (0, 0)) (singleEnds d a u c U) := by
  intro U
  rw [full, full_product]
  let A := v (0, 0)
  let X := v (1, 0)
  let Y := v (0, 1)
  let Z := v (1, 1)
  change
    (body β A * join β (vertical A true) (vertical X false) *
        join β (horizontal A true) (horizontal Y false)) *
      ((body β X * join β (vertical X true) (vertical A false) *
          join β (horizontal X true) (horizontal Z false)) *
        ((body β Y * join β (vertical Y true) (vertical Z false) *
            join β (horizontal Y true) (horizontal A false)) *
          (body β Z * join β (vertical Z true) (vertical Y false) *
            join β (horizontal Z true) (horizontal X false)))) = _
  have hx := join_comm β (vertical X true) (vertical A false)
  have hy := join_comm β (horizontal Y true) (horizontal A false)
  rw [hx, hy]
  simp only [U, singleBase, removed, singleEnds, Fintype.prod_bool, Bool.not_false, Bool.not_true,
    xPart, yPart, cornerPart]
  ac_rfl

private theorem single_sum (h : Ends n S d u → ℝ) :
    (∑ v : All W H n S,
      full β v * charge β h (v (0,0)) (singleEnds d a u c (S := S) (fun i => v i.val))) =
      ∑ y : Pillow.Pieces W H E n S.val, singleBase β d a u c (S := S) y *
        h (singleEnds d a u c y) := by
  let f := singleGrid d a u c n S
  calc
    _ = ∑ z : Space.Rect n S.val d u × Pillow.Pieces W H E n S.val,
        singleBase β d a u c (S := S) z.2 *
          (removed β z.1 (singleEnds d a u c z.2) * charge β h z.1 (singleEnds d a u c z.2)) := by
      refine Fintype.sum_equiv f _ _ fun v => ?_
      rw [single_full β d a u c v,mul_assoc]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only
      rw [← Finset.mul_sum,integrate]

variable {d a u c} {k : ℕ} (D : Axis k d a) (U : Axis k u c)

theorem large_total {m : ℕ} [NeZero m] {A C : ℕ+}
    (hx : d.val+A.val = m*(k+1)) (hy : u.val+C.val = m*(k+1)) (h : Ends n S d u → ℝ) :
    (Defect.Chess.double β n S).total (Slab.Chess.origin m m (localMark β D U h)) =
      Complex.ofReal (∑ y : Pillow.Pieces (Cell.split d A) (Cell.split u C) E n S.val,
        singleBase β d A u C (S := S) y * h (singleEnds d A u C y)) := by
  rw [← single_sum]
  exact whole_total β n S (Cell.split d A) (Cell.split u C) (D.single_length hx) (U.single_length hy)
    D.pad.val U.pad.val _ _ (large_mark β D U hx hy h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark
end
