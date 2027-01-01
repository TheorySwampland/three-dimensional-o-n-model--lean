module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Context
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Template
public import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The three linear readings at the distinguished opening remain linear after every transfer and after multiplication by a sibling forest. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree

open Finset
open scoped Classical

variable {E J ι κ : Type} [CommRing E]

variable [CommRing J] [Module J E] [Fintype κ]

namespace Template

variable (c : Template E J κ)

theorem combine_smul (K : κ → κ → J) (L : κ → E →ₗ[J] J) (x : E) (r : J) :
    c.combine K L (r • x) = r • c.combine K L x := by
  change (∑ i, (∑ j, K i j * L j (r • x)) • c.front i) =
    r • ∑ i, (∑ j, K i j * L j x) • c.front i
  simp only [map_smul,smul_eq_mul,Finset.smul_sum,smul_smul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  exact congrArg (· • c.front i) (sum_congr rfl fun j _ => mul_left_comm _ _ _)

theorem erase_smul (x : E) (r : J) : c.wall.erase (r • x) = r • c.wall.erase x := by
  change r • x - c.combine c.dual c.rear (r • x) = r • (x - c.combine c.dual c.rear x)
  rw [c.combine_smul,smul_sub]

theorem inside_smul (x : E) (r : J) : c.wall.inside (r • x) = r • c.wall.inside x := by
  change -c.combine c.dual c.moved (r • x) = r • (-c.combine c.dual c.moved x)
  rw [c.combine_smul,smul_neg]

end Template

namespace Context

structure Linear (f : Context E J) : Prop where
  value : ∀ r : J, ∀ x : E, f.value (r • x) = r * f.value x
  variation : ∀ r : J, ∀ x : E, f.variation (r • x) = r * f.variation x
  sibling : ∀ r : J, ∀ x : E, f.sibling (r • x) = r * f.sibling x

theorem linear_start (V H : E →ₗ[J] J) : Linear (start (Template.read V H)) := by
  constructor
  · exact fun r x => V.map_smul r x
  · exact fun r x => H.map_smul r x
  intro r x
  exact (mul_zero r).symm

variable {f : Context E J} (h : f.Linear)
include h

theorem Linear.below (c : Template E J κ) (k : Bool) : (f.below c.wall k).Linear := by
  constructor
  · intro r x
    change f.value (c.wall.erase (r • x)) = r * f.value (c.wall.erase x)
    rw [c.erase_smul,h.value]
  · intro r x
    cases k <;> simp [Context.below,Reading.pull,c.erase_smul,c.inside_smul,
      h.value,h.variation,mul_add]
  intro r x
  change f.sibling (c.wall.erase (r • x)) = r * f.sibling (c.wall.erase x)
  rw [c.erase_smul,h.sibling]

theorem Linear.beside [IsScalarTower J E E] (y : Branch E ι) : (f.beside y).Linear := by
  constructor
  · intro r x
    change f.value (r • x * y.base) = r * f.value (x*y.base)
    rw [smul_mul_assoc,h.value]
  · intro r x
    change f.variation (r • x * y.base) = r * f.variation (x*y.base)
    rw [smul_mul_assoc,h.variation]
  intro r x
  change f.sibling (r • x*y.base) - f.variation (r • x*y.missing) + f.value (r • x*y.closed) =
    r * (f.sibling (x*y.base) - f.variation (x*y.missing) + f.value (x*y.closed))
  simp only [smul_mul_assoc,h.sibling,h.variation,h.value,mul_sub,mul_add]

end Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree
end
