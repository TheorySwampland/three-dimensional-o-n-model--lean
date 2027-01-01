module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Path
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The exact opening and seam identities inside an arbitrary exterior, before integration over the insertion point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree

open Finset
open scoped Classical

variable {E J ι κ : Type} [CommRing E]

variable [CommRing J] [Module J E] [Fintype κ]

namespace Path

variable {i : ι} {k : Bool} {F : Branch E ι → Branch E ι}
    (h : Path J i k F) (c : Template E J κ) (V H : E →ₗ[J] J) (x : Branch E ι)
local notation "R₀" => Template.read V H

include h

theorem opening (hx : k = false → x.Outside) :
    (R₀).root (F (c.wall.pass k i x)) = (R₀).root (F x) -
      ∑ l, ∑ j, c.dual l j *
        if k then Context.cap c x j * V (F (Branch.leaf (c.front l))).base
        else c.rear j x.base * (R₀).root (F (Branch.leaf (c.front l))) := by
  obtain ⟨g,hg,sg,vg⟩ := h _ (Context.linear_start V H)
  have hb (y) : V (F y).base = g.value y.base := (vg y).1
  have hr (y) : (R₀).root (F y) = g.read y :=
    (Context.read_start (F y) (R₀)).symm.trans (vg y).2.1
  cases k
  · simp only [hr,Bool.false_eq_true,ite_false,← mul_assoc]
    exact Context.open_outside c x i hg (hx rfl)
  simp only [hr,hb,ite_true,← mul_assoc]
  exact Context.open_inside c x i hg (sg rfl rfl)

theorem seam (h₁ : x.first i = 0) (h₂ : x.second i = 0) :
    (R₀).edge (F (c.wall.pass k i x)) i =
      ∑ l, ∑ j, (-c.dual l j *
        (if k then c.rear j x.base * (R₀).root (F (Branch.leaf (c.front l)))
        else c.moved j x.base * V (F (Branch.leaf (c.front l))).base) +
          c.correction l j * c.rear j x.base * V (F (Branch.leaf (c.front l))).base) := by
  obtain ⟨g,hg,sg,vg⟩ := h _ (Context.linear_start V H)
  have hb (y) : V (F y).base = g.value y.base := (vg y).1
  have hr (y) : (R₀).root (F y) = g.read y :=
    (Context.read_start (F y) (R₀)).symm.trans (vg y).2.1
  refine (vg _).2.2.trans ?_
  simp only [hb,hr]
  exact Context.edge_at c x i hg k (fun hk => sg hk rfl) h₁ h₂

end Path

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree
end
