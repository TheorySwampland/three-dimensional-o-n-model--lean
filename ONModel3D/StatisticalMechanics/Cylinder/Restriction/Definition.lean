module

public import ONModel3D.StatisticalMechanics.Cylinder.Definition.Mode
import Mathlib.Tactic

/-! The stabilizer of the first axis in the full orthogonal group,
including reflections of the transverse space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction

open scoped InnerProductSpace

variable {N : ℕ+}

theorem mul_col (g h : GroupO N) (hh : ∀ i, h.val i 0 = if i = 0 then 1 else 0)
    (i : Fin N) : (g * h).val i 0 = g.val i 0 := by
  change (g.val * h.val) i 0 = _
  simp [Matrix.mul_apply, hh]

def H (N : ℕ+) : Subgroup (GroupO N) where
  carrier := {g | ∀ i, g.val i 0 = if i = 0 then 1 else 0}
  one_mem' := fun i => Matrix.one_apply
  mul_mem' := fun {g h} hg hh i => (mul_col g h hh i).trans (hg i)
  inv_mem' := by
    intro g hg i
    rw [← mul_col g⁻¹ g hg i, inv_mul_cancel]
    exact Matrix.one_apply

theorem mem_H (g : GroupO N) : g ∈ H N ↔ ∀ i, g.val i 0 = if i = 0 then 1 else 0 := Iff.rfl

theorem col_zero (g : H N) (i : Fin N) : g.val.val i 0 = if i = 0 then 1 else 0 :=
  g.property i

theorem row_zero (g : H N) (i : Fin N) : g.val.val 0 i = if i = 0 then 1 else 0 :=
  col_zero g⁻¹ i

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction
end
