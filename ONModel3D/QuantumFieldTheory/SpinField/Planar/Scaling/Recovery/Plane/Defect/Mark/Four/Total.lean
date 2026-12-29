module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Four.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Four.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Whole

/-! Sum the charged full path over the four deleted blocks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Balance.Heat.Board.Pillow.Tile (Grid Outer)
open Pressure.Thermal.Pillow (alternate)
open scoped Classical

set_option synthInstance.maxSize 2048

variable (d a u c : ℕ+) {n : ℕ} {S : ℕ+}

local notation "W" => alternate d a
local notation "H" => alternate u c

theorem grid_total (h : Ends n S d u → ℝ) :
    (∑ v : All W H n S, full v *
      (∏ r, ∏ t, charge h ((grid d a u c n S v).1 r t)
        (outsideEnds (S := S) (grid d a u c n S v).2 r t))) =
    ∑ U : Outer n S.val d a u c, supplied h U := by
  let f (A : Grid n S.val d u) (U : Outer n S.val d a u c) :=
    (base (S := S) U * (∏ r, ∏ t, removed (A r t) (outsideEnds (S := S) U r t))) *
      ∏ r, ∏ t, charge h (A r t) (outsideEnds (S := S) U r t)
  calc
    _ = ∑ v : Grid n S.val d u × Outer n S.val d a u c, f v.1 v.2 := by
      refine Fintype.sum_equiv (grid d a u c n S) _ _ fun v => ?_
      dsimp only [f]
      rw [full_four d a u c v]
    _ = _ := by
      rw [Fintype.sum_prod_type_right']
      exact Finset.sum_congr rfl fun U _ => integrate_four h U

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
