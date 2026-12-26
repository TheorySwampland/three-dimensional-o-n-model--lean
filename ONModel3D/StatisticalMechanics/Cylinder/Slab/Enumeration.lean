module

public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Order
import Mathlib.Tactic

/-! Order the two families by increasing diagonal coordinate on an
integer lift. Reversing a diagonal reverses each family separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace

variable {N L : ℕ+} {β : ℝ} {m n k d a u : ℕ}

def orient (rev : Bool) (j : Fin (2*a)) := if rev then j.rev else j

def number (rev : Bool) (i : Label a) : Fin (4*a) :=
  ⟨(if i.1 then 2*a else 0) + (orient rev i.2).val, by
    have h := (orient rev i.2).isLt
    split <;> omega⟩

theorem number_bijective (rev : Bool) (a : ℕ) : Function.Bijective (number (a := a) rev) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [Label]; omega⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have he : (if i then 2*a else 0) + (orient rev x).val =
      (if j then 2*a else 0) + (orient rev y).val := congrArg Fin.val h
  have hx := (orient rev x).isLt
  have hy := (orient rev y).isLt
  have hij : i = j := by cases i <;> cases j <;> simp at he ⊢ <;> omega
  subst j
  have hv : orient rev x = orient rev y := Fin.ext (Nat.add_left_cancel he)
  have hor : Function.Injective (orient (a := a) rev) := by
    cases rev
    · exact fun _ _ h => h
    exact Fin.rev_injective
  rw [hor hv]

def enumeration (rev : Bool) (a : ℕ) : Fin (4*a) ≃ Label a :=
  (Equiv.ofBijective _ (number_bijective rev a)).symm

theorem number_enumeration (rev : Bool) (i : Fin (4*a)) :
    number rev (enumeration rev a i) = i :=
  (Equiv.ofBijective _ (number_bijective rev a)).apply_symm_apply i

def origin (rev : Bool) (a d : ℕ) : ℤ :=
  if rev then -↑((2*a-1)*d) else 0

theorem orient_shift (rev : Bool) (d : ℕ) (i : Fin (2*a)) :
    origin rev a d + (orient rev i).val * (d : ℤ) =
      if rev then -↑(i.val*d) else ↑(i.val*d) := by
  cases rev
  · simp [origin, orient]
  have he : 2*a - 1 = i.rev.val + i.val := by rw [Fin.val_rev]; omega
  simp only [origin, orient, ite_true, he]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end
