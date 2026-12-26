module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique.Definition
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring

/-! Each scalar observation adds one positive semidefinite rank-one
matrix at its site. Several observations may be attached to the same site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique

open Stiffness.Predict
open scoped InnerProductSpace

variable {V I : Type} {N : ℕ+}

def rankOne (z : SpinSpace N) : Matrix (Fin N) (Fin N) ℝ := Matrix.vecMulVec z z

theorem positive_rankOne (z : SpinSpace N) : (rankOne z).PosSemidef := by
  have hs : star (z.ofLp) = z.ofLp := funext fun _ => star_trivial _
  simpa only [hs, rankOne] using Matrix.posSemidef_vecMulVec_self_star z.ofLp

private def form (y : SpinSpace N) (B : Matrix (Fin N) (Fin N) ℝ) :=
  ∑ k, ∑ l, y k * B k l * y l

private theorem form_rankOne (y z : SpinSpace N) : form y (rankOne z) = ⟪z,y⟫_ℝ^2 := by
  simp only [form, rankOne, Matrix.vecMulVec_apply, PiLp.inner_apply, Real.inner_apply, sq,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem form_add (y : SpinSpace N) (B C : Matrix (Fin N) (Fin N) ℝ) :
    form y (B+C) = form y B + form y C := by
  simp only [form, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

variable [Fintype I]

private theorem form_sum (y : SpinSpace N) (C : I → Matrix (Fin N) (Fin N) ℝ) :
    form y (∑ i, C i) = ∑ i, form y (C i) := by
  simp only [form, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := I))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable [DecidableEq V] {B : V → Matrix (Fin N) (Fin N) ℝ}

def update (B : V → Matrix (Fin N) (Fin N) ℝ) (p : I → V) (z : I → SpinSpace N)
    (j : V) : Matrix (Fin N) (Fin N) ℝ :=
  B j + ∑ i, if p i = j then rankOne (z i) else 0

def collect (p : I → V) (z : I → SpinSpace N) (j : V) : SpinSpace N :=
  ∑ i, if p i = j then z i else 0

theorem positive_update (hb : ∀ j, (B j).PosSemidef) (p : I → V) (z : I → SpinSpace N) (j : V) :
    (update B p z j).PosSemidef := by
  refine (hb j).add (Matrix.posSemidef_sum _ fun i _ => ?_)
  split
  · exact positive_rankOne _
  · exact Matrix.PosSemidef.zero

variable [Fintype V]

theorem cost_update (B : V → Matrix (Fin N) (Fin N) ℝ) (p : I → V)
    (z : I → SpinSpace N) (y : V → SpinSpace N) :
    Gaussian.cost (update B p z) (flatten y) =
      Gaussian.cost B (flatten y) + ∑ i, ⟪z i, y (p i)⟫_ℝ^2 := by
  change (∑ j, form (y j) (update B p z j)) = (∑ j, form (y j) (B j)) + _
  simp only [update, form_add, form_sum, Finset.sum_add_distrib]
  refine congrArg (_ + ·) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (p i)]
  · simp [form_rankOne]
  · intro j _ hj
    simp [hj.symm,form]
  · simp

theorem inner_collect (p : I → V) (z : I → SpinSpace N) (y : V → SpinSpace N) :
    (∑ j, ⟪collect p z j, y j⟫_ℝ) = ∑ i, ⟪z i, y (p i)⟫_ℝ := by
  simp only [collect, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (p i)]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique
end
