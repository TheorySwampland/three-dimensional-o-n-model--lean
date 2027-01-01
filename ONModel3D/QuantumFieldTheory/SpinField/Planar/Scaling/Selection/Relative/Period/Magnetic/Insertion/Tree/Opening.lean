module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Linear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Opening a cut follows the insertion into the correct side. The complementary side contributes the response of exactly one seam, including the derivative of the inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree

open Finset
open scoped Classical

variable {E J ι κ : Type} [CommRing E]

variable [CommRing J] [Module J E] [Fintype κ]

namespace Context

variable {f : Context E J} (c : Template E J κ) (x : Branch E ι) (i : ι) (h : f.Linear)

def cap (j : κ) := c.moved j x.openPart + c.rear j x.closed

include h

theorem open_inside (h₀ : f.sibling = 0) :
    f.read (c.wall.pass true i x) = f.read x -
      ∑ l, ∑ j, c.dual l j * cap c x j * f.value (c.front l) := by
  rw [read,read,h₀,AddMonoidHom.zero_apply,AddMonoidHom.zero_apply,add_zero,add_zero,
    Reading.root,Reading.root,c.wall.open_inside,c.wall.closed_inside,c.erase_apply]
  have he : c.wall.inside x.openPart =
      -(∑ l, (∑ j, c.dual l j * c.moved j x.openPart) • c.front l) := rfl
  rw [he]
  simp only [map_add,map_neg,map_sub,map_sum,h.value,cap,mul_add,add_mul,sum_add_distrib,sum_mul]
  abel

theorem open_outside (hx : x.Outside) :
    f.read (c.wall.pass false i x) = f.read x -
      ∑ l, ∑ j, c.dual l j * c.rear j x.base * f.read (Branch.leaf (ι := ι) (c.front l)) := by
  rw [f.read_outside _ (c.wall.outside i hx),f.read_outside x hx]
  have he : (c.wall.pass false i x).base = c.wall.erase x.base := rfl
  have hl (l : κ) := f.read_outside (Branch.leaf (ι := ι) (c.front l)) (Branch.leaf_outside _)
  simp only [hl]
  simp only [he,c.erase_apply,AddMonoidHom.add_apply,
    map_sub,map_sum,h.variation,h.sibling,Branch.leaf,mul_add,sum_add_distrib,sum_mul]

theorem edge_at (k : Bool) (h₀ : k = true → f.sibling = 0)
    (hx : x.first i = 0) (hz : x.second i = 0) :
    f.toReading.edge (c.wall.pass k i x) i = ∑ l, ∑ j,
      (-c.dual l j * (if k then c.rear j x.base * f.read (Branch.leaf (ι := ι) (c.front l))
        else c.moved j x.base * f.value (c.front l)) +
      c.correction l j * c.rear j x.base * f.value (c.front l)) := by
  let V : E →ₗ[J] J := {f.value with map_smul' := h.value}
  let H : E →ₗ[J] J := {f.variation with map_smul' := h.variation}
  rw [Reading.edge,(c.wall.fresh k hx hz).1,(c.wall.fresh k hx hz).2]
  refine (c.defect V H k x.base).trans ?_
  cases k
  · rfl
  simp only [read_zero f _ (h₀ rfl) (Branch.leaf_outside _)]
  rfl

end Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree
end
