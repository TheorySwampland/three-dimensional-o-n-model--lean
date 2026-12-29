module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Exterior
import Mathlib.Tactic.Ring

/-! Each of the four local readings supplies its two idle edges
and two marked edges. Their product restores the physical complement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Balance.Heat.Board Balance.Heat.Board.Space
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical
open Balance.Heat.Board.Pillow.Tile

set_option synthInstance.maxSize 2048

variable {n : ℕ} {S d a u c : ℕ+}

def outsideEnds (U : Outer n S.val d a u c) (r t : Bool) : Ends n S d u where
  x s := vertical (U.1 r (!s)) t
  y s := horizontal (U.2.1 (!s) t) r

def base (U : Outer n S.val d a u c) : ℝ :=
  (∏ r, ∏ z, body (U.1 r z)) * (∏ s, belt (U.2.1 s) (U.2.2 s)) *
    (∏ r, ∏ s, ∏ z, Space.join (horizontal (U.1 r z) (!s)) (horizontal (U.2.2 s z) r))


private theorem x_product (f : Bool → Bool → Bool → ℝ) :
    (∏ r, ∏ t, ∏ s, f r (!s) t) =
      (∏ r, ∏ z, f r z false) * (∏ r, ∏ z, f r z true) := by
  simp only [Fintype.prod_bool,Bool.not_true,Bool.not_false]
  ac_rfl

private theorem y_product (f : Bool → Bool → Bool → ℝ) :
    (∏ r, ∏ t, ∏ s, f (!s) r t) = ∏ s, ∏ t, ∏ r, f s r t := by
  simp only [Fintype.prod_bool,Bool.not_true,Bool.not_false]
  ac_rfl

theorem fill_four (q : Marks n S.val d) (U : Outer n S.val d a u c) :
    base U * (∏ r, ∏ t, fill (fun s => q (!s) r t) (outsideEnds U r t)) = exterior q U := by
  have hx := x_product (fun r z t => idle (vertical (U.1 r z) t))
  have hy := y_product (fun s r t => cover (q s r t) (horizontal (U.2.1 s t) r))
  simp only [fill,outsideEnds,Finset.prod_mul_distrib]
  rw [hx,hy]
  simp only [base,exterior,opening,cylinder,Finset.prod_mul_distrib]
  ring

def supplied (h : Ends n S d u → ℝ) (U : Outer n S.val d a u c) : ℝ :=
  base U * ∏ r, ∏ t, h (outsideEnds U r t)

theorem integrate_four (h : Ends n S d u → ℝ) (U : Outer n S.val d a u c) :
    (∑ A : Grid n S.val d u,
      (base U * (∏ r, ∏ t, removed (A r t) (outsideEnds U r t))) *
        ∏ r, ∏ t, charge h (A r t) (outsideEnds U r t)) =
      supplied h U := by
  simp only [supplied,← integrate h,Finset.mul_sum,Fintype.prod_sum,Finset.prod_mul_distrib,
    mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
