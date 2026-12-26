module

public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Definition
import Mathlib.Tactic

/-! Simultaneous change of basis in the tensor slots, symmetric separately at each momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {I : Type} {a : Occupation}

/-- Slot functions which do not depend on the order within each occupied mode. -/
def symmetric (I : Type) (a : Occupation) : Submodule ℂ ((Slot a → I) → ℂ) where
  carrier := {v | ∀ π : Equiv.Perm (Slot a), (∀ t, (π t).1 = t.1) → ∀ i, v (i ∘ π) = v i}
  zero_mem' := fun _ _ _ => rfl
  add_mem' {x y} hx hy π hπ i := by
    rw [Pi.add_apply, Pi.add_apply, hx π hπ i, hy π hπ i]
  smul_mem' c x hx π hπ i := by
    rw [Pi.smul_apply, Pi.smul_apply, hx π hπ i]

theorem symmetric_apply (v : symmetric I a) (π : Equiv.Perm (Slot a))
    (hπ : ∀ t, (π t).1 = t.1) (i : Slot a → I) : v.val (i ∘ π) = v.val i :=
  v.property π hπ i

variable [Fintype I]

def change (a : Occupation) (A : Matrix I I ℂ) : Module.End ℂ ((Slot a → I) → ℂ) where
  toFun v i := ∑ j, (∏ t, A (i t) (j t)) * v j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_left_comm]

theorem change_apply (A : Matrix I I ℂ) (v : (Slot a → I) → ℂ) (i : Slot a → I) :
    change a A v i = ∑ j, (∏ t, A (i t) (j t)) * v j := rfl

theorem change_mem (A : Matrix I I ℂ) (v : (Slot a → I) → ℂ) (hv : v ∈ symmetric I a) :
    change a A v ∈ symmetric I a := by
  intro π hπ i
  symm
  rw [change_apply, change_apply]
  refine Fintype.sum_equiv (π.symm.arrowCongr (Equiv.refl I)) _ _ fun j => ?_
  change (∏ t, A (i t) (j t)) * v j =
    (∏ t, A (i (π t)) (j (π t))) * v (j ∘ π)
  rw [hv π hπ j, Equiv.prod_comp π (fun t => A (i t) (j t))]

def power (a : Occupation) (A : Matrix I I ℂ) : Module.End ℂ (symmetric I a) :=
  (change a A).restrict (change_mem A)

theorem power_apply (A : Matrix I I ℂ) (v : symmetric I a) :
    (power a A v).val = change a A v.val := rfl

theorem change_mul (A B : Matrix I I ℂ) (v : (Slot a → I) → ℂ) :
    change a (A * B) v = change a A (change a B v) := by
  funext i
  simp only [change_apply, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib,
    sum_mul, mul_assoc, mul_sum]
  rw [sum_comm]

theorem power_mul (a : Occupation) (A B : Matrix I I ℂ) :
    power a (A * B) = power a A * power a B :=
  LinearMap.ext fun v => Subtype.ext (change_mul A B v.val)

variable [DecidableEq I]

theorem power_diagonal (z : I → ℂ) (v : symmetric I a) (i : Slot a → I) :
    (power a (Matrix.diagonal z) v).val i = (∏ t, z (i t)) * v.val i := by
  rw [power_apply, change_apply, sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ hji
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hji
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ t)
      (by rw [Matrix.diagonal_apply, ite_eq_right ht.symm])) _

theorem power_one (a : Occupation) (I : Type) [Fintype I] [DecidableEq I] :
    power a (1 : Matrix I I ℂ) = 1 := by
  refine LinearMap.ext fun v => Subtype.ext (funext fun i => ?_)
  simpa using power_diagonal (fun _ => (1 : ℂ)) v i

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
