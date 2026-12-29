module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Path
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Data.Fintype.BigOperators

/-! # Boundary contractions for a reflected column of cells -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder Matrix


/-- A cell is a finite string of layers. Its two ends are paired with
the neighboring cells by a common boundary index. -/
structure Chain (I J : Type*) where
  left : J → I → ℂ
  right : I → J → ℂ
  reverse : I ≃ I
  reflect : ∀ x a b, left a (reverse x) * right (reverse x) b =
    star (left b x * right x a)

namespace Chain

variable {I J : Type*} (D : Chain I J)

def mirror (f : I → ℂ) (x : I) := star (f (D.reverse x))

def glue [Fintype J] (x y : I) := ∑ a, D.right x a * D.left a y

def matrix [Fintype I] (f : I → ℂ) : Matrix J J ℂ :=
  fun a b => ∑ x, D.left a x * D.right x b * f x

def partition [Fintype I] [Fintype J] {n : ℕ} [NeZero n] (F : ZMod n → I → ℂ) :=
  ∑ x : ZMod n → I, ∏ t, D.glue (x t) (x (t+1)) * F t (x t)

variable [Fintype I]

theorem matrix_mirror (f : I → ℂ) : D.matrix (D.mirror f) = (D.matrix f)ᴴ := by
  ext a b
  rw [conjTranspose_apply]
  change (∑ x, D.left a x * D.right x b * star (f (D.reverse x))) =
    star (∑ x, D.left b x * D.right x a * f x)
  rw [star_sum]
  refine Fintype.sum_equiv D.reverse _ _ fun x => ?_
  rw [D.reflect, star_mul,star_star,mul_comm]

theorem matrix_one : (D.matrix 1).IsHermitian := by
  change (D.matrix 1)ᴴ = D.matrix 1
  rw [← matrix_mirror]
  exact congrArg D.matrix (funext fun x => by simp [mirror])

variable [Fintype J] [DecidableEq J] {n : ℕ} [NeZero n]

theorem trace (F : ZMod n → I → ℂ) :
    Matrix.trace (Cycle.word (fun t => D.matrix (F t))) = D.partition F := by
  rw [Cycle.trace_word, partition]
  simp only [matrix, Fintype.prod_sum, glue, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  refine Fintype.sum_equiv ((Equiv.addRight (1 : ZMod n)).symm.arrowCongr (Equiv.refl J)) _ _ fun a => ?_
  have hs (t : ZMod n) : ((Equiv.addRight (1 : ZMod n)).symm.arrowCongr (Equiv.refl J)) a t = a (t+1) := rfl
  have h : (∏ t : ZMod n, D.left (a (t+1)) (x (t+1))) =
      ∏ t : ZMod n, D.left (a t) (x t) :=
    Equiv.prod_comp (Equiv.addRight (1 : ZMod n)) (fun t => D.left (a t) (x t))
  simp only [Finset.prod_mul_distrib,hs,h]
  rw [mul_comm (∏ t, D.left (a t) (x t))]

theorem trace_one (n : ℕ) [NeZero n] :
    Matrix.trace (D.matrix 1 ^ n) = D.partition (n := n) 1 := by
  rw [← Cycle.word_const (n := n) (D.matrix 1)]
  exact D.trace 1

end Chain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
