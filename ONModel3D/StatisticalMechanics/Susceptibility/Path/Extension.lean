module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Opening

/-! The two possible orientations of a bond appear once each in the extension
rule. A field letter has only a single slot and ends the walk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open scoped ENNReal
open Weight
open Stiffness.Spectator (unit unit_cast)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) (f : V → ℝ)

def takeSlot (p : Degree V) (c : Fin 3) (x : V) (l : Link V E) : Weight (V → ℕ) :=
  scalar (price A f l * (ends A l (c,x) : ℝ≥0∞)) * paired A f (p + ends A l - unit (c,x))

theorem take_bond (p : Degree V) (c : Fin 3) (x : V) (e : E) :
    takeSlot A f p c x (c, .inl e) =
      ∑ b : Bool, if origin A (e,b) = x then
        scalar (rate A (e,b)) * paired A f (p + unit (c, dest A (e,b))) else 0 := by
  rw [Fintype.sum_bool]
  have hu : (unit (c, A.u e) (c,x) : ℝ≥0∞) = if A.u e = x then 1 else 0 := by
    simp [unit_cast]
  have hv : (unit (c, A.v e) (c,x) : ℝ≥0∞) = if A.v e = x then 1 else 0 := by
    simp [unit_cast]
  have h (p : Degree V) (y : V) : p + (unit (c,x) + unit (c,y)) - unit (c,x) =
      p + unit (c,y) := by
    rw [add_comm (unit (c,x)), ← add_assoc]
    exact funext fun _ => Nat.add_sub_cancel _ _
  simp only [takeSlot, price, linkRate, ends, Pi.add_apply, Nat.cast_add, hu, hv, mul_add, map_add,
    add_mul, origin, dest, Stiffness.Spectator.source, Stiffness.Spectator.target, rate,
    Bool.false_eq_true, ite_false, ite_true]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases hux : A.u e = x <;> simp [hux, h]
  · rw [add_comm (unit (c, A.u e))]
    by_cases hvx : A.v e = x <;> simp [hvx, h]

theorem take_field (p : Degree V) (c : Fin 3) (x : V) :
    ∑ y, takeSlot A f p c x (c, .inr y) =
      scalar (ENNReal.ofReal (fieldRate f c x)) * paired A f p := by
  rw [Finset.sum_eq_single x]
  · have h : p + unit (c,x) - unit (c,x) = p := funext fun _ => Nat.add_sub_cancel _ _
    simp [takeSlot, price, linkRate, ends, unit_cast, h]
  · intro y _ hy
    simp [takeSlot, ends, unit_cast, hy]
  · simp

theorem take_all (p : Degree V) (c : Fin 3) (x : V) :
    ∑ l, takeSlot A f p c x l =
      scalar (ENNReal.ofReal (fieldRate f c x)) * paired A f p +
        (graph A).next x (fun z => paired A f (p + unit (c,z))) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
  · rw [Fintype.sum_sum_type, take_field, add_comm]
    simp only [take_bond, Chain.next, graph, Fintype.sum_prod_type]
    rfl
  · intro b _ hb
    refine Finset.sum_eq_zero fun r _ => ?_
    cases r <;> simp [takeSlot, ends, unit_cast, hb]
  · simp

theorem extension (p : Degree V) (c : Fin 3) (x : V) :
    paired A f (p + unit (c,x)) = (graph A).site x *
      ((scalar (p (c,x) : ℝ≥0∞) * paired A f (p - unit (c,x)) +
        scalar (ENNReal.ofReal (fieldRate f c x)) * paired A f p) +
          (graph A).next x (fun z => paired A f (p + unit (c,z)))) := by
  rw [paired_slot, add_assoc, ← take_all]
  rfl

theorem expansion (p : Degree V) (c : Fin 3) (x : V) :
    paired A f (p + unit (c,x)) =
      ∑ y, segment A x y * (scalar (p (c,y) : ℝ≥0∞) * paired A f (p - unit (c,y)) +
        scalar (ENNReal.ofReal (fieldRate f c y)) * paired A f p) :=
  (graph A).solve (F := fun z => paired A f (p + unit (c,z)))
    (U := fun y => scalar (p (c,y) : ℝ≥0∞) * paired A f (p - unit (c,y)) +
      scalar (ENNReal.ofReal (fieldRate f c y)) * paired A f p)
    (extension A f p c) x

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
