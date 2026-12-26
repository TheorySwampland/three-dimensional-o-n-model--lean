module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge.Mixed

/-! A penalized leg either stops at the other real leg or
differentiates the penalty. The second term has a nonpositive sign, giving
the comparison to the same pair of virtual labels on every shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge

open Finset
open Wick (mass through)

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {a b d : Fin N}
  {J : V → V → ℝ} {h : V → SpinSpace N} {f : (V → SpinSpace N) → ℝ} {s w : V → ℝ}

namespace Model

variable (A : Model J h f b d s)
include A

theorem penalty_eq (i k u j : V) (r : V → ℝ) :
    mass J h (fun y => f y * y i b * y k b * y u d * y j d) r =
      through J h (fun y => f y * y i b * y k b) u j r -
        ∑ l, s l * through J h (fun y => f y * y i b * y k b * y l d * y j d) u l r := by
  let F (y : V → SpinSpace N) := f y * y i b * y k b
  let G (l : V) (y : V → SpinSpace N) := F y * y l d * y j d
  have hc : ContDiff ℝ 1 F := (A.smooth.mul (Pair.smooth i b)).mul (Pair.smooth k b)
  have hg (l : V) : Continuous (G l) := Pair.continuous_pair hc.continuous l j d
  have he (l : V) : through J h
      (fun y => Pair.delta l j * F y + -s l * G l y) u l r =
        Pair.delta l j * through J h F u l r - s l * through J h (G l) u l r := by
    rw [Pair.through_add (hc.continuous.const_mul _) ((hg l).const_mul _),
      Pair.through_const_mul hc.continuous, Pair.through_const_mul (hg l),
      neg_mul, sub_eq_add_neg]
  have hv : (fun y => F y * y u d * y j d) = fun y => F y * y j d * y u d :=
    funext fun _ => mul_right_comm _ _ _
  change mass J h (fun y => F y * y u d * y j d) r =
    through J h F u j r - ∑ l, s l * through J h (G l) u l r
  rw [hv, Pair.leg A.symm (hc.mul (Pair.smooth j d)) (A.triple_derivative i k j)]
  simp only [A.zero, zero_mul, add_zero]
  refine Eq.trans (Finset.sum_congr rfl fun l _ => he l) ?_
  simp [Finset.sum_sub_distrib, Pair.delta, ite_mul]

theorem penalty_le (i k u j : V) (r : V → ℝ) :
    mass J h (fun y => f y * y i b * y k b * y u d * y j d) r ≤
      through J h (fun y => f y * y i b * y k b) u j r := by
  rw [A.penalty_eq]
  exact sub_le_self _ (sum_nonneg fun l _ =>
    mul_nonneg (A.penalty l) (A.mixed_through_nonneg u l i k l j r))

theorem chain (i j k : V) :
    0 ≤ mass J h (fun y => f y * y i b * y k b * y i d * y j d) 1 ∧
    mass J h (fun y => f y * y i b * y k b * y i d * y j d) 1 ≤
      through J h (fun y => f y * y i b * y k b) i j 1 ∧
    through J h (fun y => f y * y i b * y k b) i j 1 =
      through J h (fun y => f y * y i b * y j b) i k 1 ∧
    through J h (fun y => f y * y i b * y j b) i k 1 ≤
      mass J h (fun y => f y * y i b * y j b) 1 := by
  have he := Pair.braid A.symm A.smooth A.flat A.free i j i k 1
  exact ⟨A.mixed_nonneg _ _ _ _ _, A.penalty_le _ _ _ _ _, he,
    he.symm.trans_le (coefficient_le A.symm A.ferro A.smooth
      A.nonneg A.flat A.free i j i k)⟩

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge
end
