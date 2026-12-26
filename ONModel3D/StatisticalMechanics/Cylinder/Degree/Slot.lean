module

public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Coefficient
import Mathlib.Tactic

/-! Separate a pair of tensor slots while retaining the exact labels on
the others. This works for arbitrary finite index types. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree

open Finset

variable {N d : ℕ+} {J : Type} {R : Action N d}

abbrev Rest (a b : J) := {j : J // j ≠ a ∧ j ≠ b}

variable {a b : J}

def restrict (a b : J) (i : J → Fin N) : Rest a b → Fin N := fun k => i k.val

variable [DecidableEq J]

def fill (i : Rest a b → Fin N) (p q : Fin N) (k : J) : Fin N :=
  if h : k = a then p else if h' : k = b then q else i ⟨k,h,h'⟩

theorem fill_left (i : Rest a b → Fin N) (p q : Fin N) : fill i p q a = p := by
  simp [fill]

theorem fill_right (hab : a ≠ b) (i : Rest a b → Fin N) (p q : Fin N) :
    fill i p q b = q := by
  simp [fill,hab.symm]

theorem fill_rest (i : Rest a b → Fin N) (p q : Fin N) (k : Rest a b) :
    fill i p q k.val = i k := by
  simp [fill,k.property.1,k.property.2]

theorem restrict_fill (i : Rest a b → Fin N) (p q : Fin N) : restrict a b (fill i p q) = i :=
  funext (fill_rest i p q)

theorem fill_restrict (a b : J) (i : J → Fin N) : fill (restrict a b i) (i a) (i b) = i := by
  funext k
  by_cases ha : k = a
  · subst k
    exact fill_left _ _ _
  by_cases hb : k = b
  · subst k
    exact fill_right (Ne.symm ha) _ _ _
  exact fill_rest _ _ _ ⟨k,ha,hb⟩

theorem fill_diagonal (a b : J) (i : J → Fin N) (p : Fin N) :
    fill (restrict a b i) p p = Function.update (Function.update i a p) b p := by
  funext k
  by_cases ha : k = a <;> by_cases hb : k = b <;> simp [fill,restrict,ha,hb]
  all_goals subst_vars; simp_all

def splitIndex (hab : a ≠ b) :
    (J → Fin N) ≃ (Rest a b → Fin N) × Fin N × Fin N where
  toFun i := (restrict a b i,i a,i b)
  invFun x := fill x.1 x.2.1 x.2.2
  left_inv := fill_restrict a b
  right_inv := by
    rintro ⟨i,p,q⟩
    simp only [restrict_fill,fill_left,fill_right hab]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree
end
