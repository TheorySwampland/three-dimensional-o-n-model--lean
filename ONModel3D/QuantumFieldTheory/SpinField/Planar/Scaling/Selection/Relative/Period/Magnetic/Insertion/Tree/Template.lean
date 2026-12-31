module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Reading
public import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Each local defect is the sum of the opposite-side template insertion and the differentiated Gram inverse. The latter uses a positive sign after the wall subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree

open Finset
open scoped Classical

variable {E J ι κ : Type} [CommRing E]

variable [CommRing J] [Module J E] [Fintype κ]

/-- The inner words, the readings against outer words, and the two
coefficient matrices. The last matrix is minus the derivative of the inverse. -/
structure Template (E J κ : Type) [CommRing E] [CommRing J] [Module J E] where
  front : κ → E
  rear : κ → E →ₗ[J] J
  moved : κ → E →ₗ[J] J
  dual : κ → κ → J
  correction : κ → κ → J

namespace Template

variable (c : Template E J κ) (V H : E →ₗ[J] J)

def combine (K : κ → κ → J) (L : κ → E →ₗ[J] J) : E →+ E where
  toFun x := ∑ i, (∑ j, K i j * L j x) • c.front i
  map_zero' := by simp
  map_add' x y := by simp only [map_add,mul_add,sum_add_distrib,add_smul]

def wall : Wall E where
  erase := AddMonoidHom.id E - c.combine c.dual c.rear
  inside := - c.combine c.dual c.moved
  inverse := c.combine c.correction c.rear

theorem combine_apply (K : κ → κ → J) (L : κ → E →ₗ[J] J) (x : E) :
    V (c.combine K L x) = ∑ i, ∑ j, K i j * L j x * V (c.front i) := by
  change V (∑ i, (∑ j, K i j * L j x) • c.front i) = _
  simp only [map_sum,map_smul,smul_eq_mul,sum_mul]

theorem erase_apply (x : E) :
    c.wall.erase x = x - ∑ i, (∑ j, c.dual i j * c.rear j x) • c.front i := rfl

def side (k : Bool) (x : E) : J :=
  ∑ i, ∑ j, (- c.dual i j * (if k then c.rear j x * H (c.front i)
    else c.moved j x * V (c.front i)) + c.correction i j * c.rear j x * V (c.front i))

theorem defect (k : Bool) (x : E) :
    H (c.wall.first k x) + V (c.wall.second k x) = c.side V H k x := by
  cases k <;>
    simp only [Wall.first,Wall.second,wall,ite_true,Bool.false_eq_true,ite_false,
      AddMonoidHom.sub_apply,AddMonoidHom.id_apply,AddMonoidHom.neg_apply,map_zero,map_add,
      map_sub,map_neg,combine_apply,side,sum_add_distrib,← mul_assoc,neg_mul,Finset.sum_neg_distrib] <;>
    abel

def read (V H : E →ₗ[J] J) : Reading E J := ⟨V.toAddMonoidHom,H.toAddMonoidHom⟩

theorem edge (k : Bool) (i : ι) (x : Branch E ι) :
    (read V H).edge (c.wall.pass k i x) i =
      ((read V H).pull c.wall k).edge x i + c.side V H k x.base := by
  rw [Reading.edge_pass,ite_eq_left rfl]
  exact congrArg (_ + ·) (c.defect V H k x.base)

end Template

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree
end
