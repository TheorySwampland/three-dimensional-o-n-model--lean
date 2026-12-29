module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Box.Large
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.One.Factor.Basic
import Mathlib.Logic.Equiv.Prod

/-! Read a translated real marking in the full periodic sum. For a
single defect, integrating the removed spin table leaves precisely
the exterior with the four neighbouring rows charged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Balance.Heat.Board
open Scaling.Equator.Loop.Time.Light
open scoped Classical

set_option synthInstance.maxSize 2048

theorem whole_total {N : ℕ+} (n : ℕ) (S : ℕ+) (W H : ZMod N.val → ℕ+) {m k : ℕ}
    [NeZero m] (hx : (Pressure.Thermal.Joint.length W).val = m*(k+1))
    (hy : (Pressure.Thermal.Joint.length H).val = m*(k+1))
    (o p : ZMod (m*(k+1))) (F : Slab.Chess.Mark (PairRow n S) k k m m)
    (g : All W H n S → ℝ)
    (he : ∀ x, Slab.Chess.read F x = Complex.ofReal (g (whole n S W H hx hy o p x))) :
    (Defect.Chess.double n S).total F =
      Complex.ofReal (∑ v, full v * g v) := by
  rw [Slab.Chess.Model.total,Complex.ofReal_sum]
  refine Fintype.sum_equiv (whole n S W H hx hy o p) _ _ fun x => ?_
  rw [Complex.ofReal_mul,he,whole_path n S W H hx hy o p]

variable (d a u c : ℕ+) {n : ℕ} {S : ℕ+}

local notation "W" => Cell.split d a
local notation "H" => Cell.split u c
local notation "E" => Cell.tiles true

def singleGrid (n : ℕ) (S : ℕ+) :
    All W H n S ≃ Space.Rect n S.val d u × Pillow.Pieces W H E n S.val := by
  let : Unique ↥(Cell.tiles false) := { default := ⟨(0,0),by decide⟩, uniq := by decide }
  exact (separate W H (Cell.tiles false) n S).trans
    ((Equiv.piUnique _).prodCongr (Equiv.refl _))

private theorem single_sum (h : Ends n S d u → ℝ) :
    (∑ v : All W H n S,
      full v * charge h (v (0,0)) (singleEnds d a u c (S := S) (fun i => v i.val))) =
      ∑ y : Pillow.Pieces W H E n S.val, singleBase d a u c (S := S) y *
        h (singleEnds d a u c y) := by
  let f := singleGrid d a u c n S
  calc
    _ = ∑ z : Space.Rect n S.val d u × Pillow.Pieces W H E n S.val,
        singleBase d a u c (S := S) z.2 *
          (removed z.1 (singleEnds d a u c z.2) * charge h z.1 (singleEnds d a u c z.2)) := by
      refine Fintype.sum_equiv f _ _ fun v => ?_
      rw [single_full d a u c v,mul_assoc]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only
      rw [← Finset.mul_sum,integrate]

variable {d a u c} {k : ℕ} (D : Axis k d a) (U : Axis k u c)

theorem large_total {m : ℕ} [NeZero m] {A C : ℕ+}
    (hx : d.val+A.val = m*(k+1)) (hy : u.val+C.val = m*(k+1)) (h : Ends n S d u → ℝ) :
    (Defect.Chess.double n S).total (Slab.Chess.origin m m (localMark D U h)) =
      Complex.ofReal (∑ y : Pillow.Pieces (Cell.split d A) (Cell.split u C) E n S.val,
        singleBase d A u C (S := S) y * h (singleEnds d A u C y)) := by
  rw [← single_sum]
  exact whole_total n S (Cell.split d A) (Cell.split u C) (D.single_length hx) (U.single_length hy)
    D.pad.val U.pad.val _ _ (large_mark D U hx hy h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
