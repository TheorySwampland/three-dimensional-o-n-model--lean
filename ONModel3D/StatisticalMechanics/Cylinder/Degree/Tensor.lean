module

public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Coefficient
import Mathlib.Tactic

/-! The simultaneous tensor rotation is a representation on the full
complex coordinate space, including the empty tensor power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree

open Finset

variable {N d : ℕ+} {J : Type} {R : Action N d}
variable [Fintype J] [DecidableEq J]

theorem rotate_apply (g : GroupO N) (x : Tensor N J) (i : J → Fin N) :
    rotate g x i = ∑ j, entry g i j * x j := rfl

theorem rotate_add (g : GroupO N) (x y : Tensor N J) :
    rotate g (x+y) = rotate g x + rotate g y := by
  funext i
  simp only [rotate_apply,Pi.add_apply,mul_add,sum_add_distrib]

theorem rotate_smul (g : GroupO N) (c : ℂ) (x : Tensor N J) :
    rotate g (c • x) = c • rotate g x := by
  funext i
  simp only [rotate_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm]

theorem rotate_one (x : Tensor N J) : rotate 1 x = x := by
  funext i
  simp [rotate_apply,entry_one,ite_mul]

theorem rotate_mul (g h : GroupO N) (x : Tensor N J) :
    rotate (g*h) x = rotate g (rotate h x) := by
  funext i
  simp only [rotate_apply,entry_mul,sum_mul,mul_assoc,mul_sum]
  rw [sum_comm]

def operator (g : GroupO N) : Module.End ℂ (Tensor N J) where
  toFun := rotate g
  map_add' := rotate_add g
  map_smul' := rotate_smul g

def representation (N : ℕ+) (J : Type) [Fintype J] [DecidableEq J] :
    Representation ℂ (GroupO N) (Tensor N J) where
  toFun := operator
  map_one' := LinearMap.ext rotate_one
  map_mul' g h := LinearMap.ext (rotate_mul g h)

theorem representation_apply (g : GroupO N) (x : Tensor N J) :
    representation N J g x = rotate g x := rfl

theorem rotate_zero (g : GroupO N) : rotate g (0 : Tensor N J) = 0 :=
  map_zero (representation N J g)

theorem rotate_single (g : GroupO N) (i j : J → Fin N) (a : ℂ) :
    rotate g (Pi.single j a) i = entry g i j * a := by
  rw [rotate_apply,sum_eq_single_of_mem j (mem_univ _),Pi.single_eq_same]
  intro k _ hk
  rw [Pi.single_eq_of_ne hk,mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree
end
