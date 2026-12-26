module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Axis
import Mathlib.Tactic

/-! A cyclic axis of even length. Reflection in a bond plane exchanges the two halves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration

open MeasureTheory Finset
open scoped InnerProductSpace

open FixedCenter.Large.Spectrum (len val_mirror val_lt val_succ)

variable {p : ℕ}

section
variable [NeZero p]

theorem even_len (hp : Even p) : ∃ m, p = len m := by
  obtain ⟨k, hk⟩ := hp
  have hp' := NeZero.pos p
  exact ⟨k-1, by unfold len; omega⟩

theorem mirror_lower (hp : Even p) (x : ZMod p) :
    (-1-x).val < p/2 ↔ ¬ x.val < p/2 := by
  obtain ⟨m, rfl⟩ := even_len hp
  rw [val_mirror]
  have := val_lt x
  unfold len at *
  omega

theorem mirror_cross (hp : Even p) (x : ZMod p)
    (h : ¬ (x.val < p/2 ↔ (x+1).val < p/2)) : -1 - (x+1) = x := by
  obtain ⟨m, rfl⟩ := even_len hp
  apply ZMod.val_injective
  rw [val_mirror]
  have := val_lt x
  rw [val_succ] at h ⊢
  unfold len at *
  split_ifs at * <;> omega

 end

variable {V : Type} [AddCommGroup V] {v : Fin 3 → V} {i : Fin 3}

/-- Projection and inclusion of a cyclic factor of a periodic graph. -/
structure Axis (v : Fin 3 → V) (i : Fin 3) (p : ℕ) where
  coord : V →+ ZMod p
  lift : ZMod p →+ V
  right : ∀ z, coord (lift z) = z
  unit : lift 1 = v i
  other : ∀ j, j ≠ i → coord (v j) = 0

namespace Axis

variable (A : Axis v i p) (a : ZMod p)

def lower (x : V) := (A.coord x - a).val < p/2

def reflect (x : V) := x - A.lift ((A.coord x - a) + (A.coord x - a) + 1)

theorem coord_unit : A.coord (v i) = 1 := A.unit ▸ A.right 1

theorem reflected (x : V) :
    A.coord (A.reflect a x) - a = -1 - (A.coord x - a) := by
  rw [reflect, map_sub, A.right]
  abel

theorem involutive (x : V) : A.reflect a (A.reflect a x) = x := by
  rw [reflect, reflected, reflect, ← sub_add_eq_sub_sub, ← map_add]
  rw [show (A.coord x - a + (A.coord x - a) + 1) +
      (-1 - (A.coord x - a) + (-1 - (A.coord x - a)) + 1) = 0 by abel, map_zero, sub_zero]

theorem reflect_main (x : V) : A.reflect a (x + v i) + v i = A.reflect a x := by
  simp only [reflect, map_add, A.coord_unit, map_sub, A.unit]
  abel

theorem reflect_side (x : V) {j : Fin 3} (h : j ≠ i) :
    A.reflect a (x + v j) = A.reflect a x + v j := by
  simp only [reflect, map_add, A.other j h, add_zero]
  abel

theorem cross [NeZero p] (hp : Even p) (x : V) (j : Fin 3)
    (h : ¬ (A.lower a x ↔ A.lower a (x + v j))) :
    j = i ∧ A.reflect a (x + v j) = x := by
  have hji : j = i := by
    by_contra hj
    exact h (by simp [lower, A.other j hj])
  subst j
  unfold lower at h
  rw [map_add, coord_unit, add_sub_right_comm] at h
  have h' := mirror_cross hp _ h
  have he : A.coord (x + v i) - a + (A.coord (x + v i) - a) + 1 = 1 := by
    rw [map_add, coord_unit]
    linear_combination -h'
  exact ⟨rfl, by rw [reflect, he, A.unit, add_sub_cancel_right]⟩

end Axis


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration
end
