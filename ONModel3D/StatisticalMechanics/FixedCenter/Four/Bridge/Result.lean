module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge.Order
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge.Penalty

/-! Central inequalities for the virtual auxiliary pair. The
field-weighted real insertion is dominated by the longitudinal insertion.
A single summation slot of the auxiliary matrix covers the weighted
four-coordinate insertion. -/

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

theorem H_nonneg (hw : ∀ k, 0 ≤ w k) (i j : V) :
    0 ≤ ∑ k, w k * mass J h (fun y => f y * y i b * y k b * y i d * y j d) 1 :=
  sum_nonneg fun k _ => mul_nonneg (hw k) (A.chain i j k).1

theorem H_marked (hw : ∀ k, 0 ≤ w k) (i j : V) :
    (∑ k, w k * mass J h (fun y => f y * y i b * y k b * y i d * y j d) 1) ≤
      ∑ k, w k * through J h (fun y => f y * y i b * y j b) i k 1 := by
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hw k)
  obtain ⟨_, h1, h2, _⟩ := A.chain i j k
  exact h1.trans_eq h2

theorem H_le (ha : Pair.Flat a f) (hab : a ≠ b) (hA : ∀ i, 0 ≤ h i a) (i j : V) :
    (∑ k, h k a * mass J h (fun y => f y * y i b * y k b * y i d * y j d) 1) ≤
      mass J h (fun y => f y * y i a * y i b * y j b) 1 := by
  rw [Pair.three A.symm A.smooth ha hab i i j 1]
  exact A.H_marked hA i j

theorem M_slot (hw : ∀ i, 0 ≤ w i) (i j : V) :
    w i * (∑ k, w k * mass J h (fun y => f y * y i b * y k b * y i d * y j d) 1) ≤
      M J h f b w i j :=
  (mul_le_mul_of_nonneg_left (A.H_marked hw i j) (hw i)).trans
    (M_term A.symm A.ferro A.smooth A.nonneg A.flat A.free hw i j i)

theorem H_excess (ha : Pair.Flat a f) (hab : a ≠ b)
    (hA : ∀ i, 0 ≤ h i a) (hw : ∀ i, h i a ≤ w i) (i j : V) :
    (∑ k, w k * mass J h (fun y => f y * y i b * y k b * y i d * y j d) 1) ≤
      mass J h (fun y => f y * y i a * y i b * y j b) 1 +
      (∑ k, (w k - h k a)) * mass J h (fun y => f y * y i b * y j b) 1 := by
  refine le_trans ?_ (add_le_add (A.H_le ha hab hA i j) le_rfl)
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  obtain ⟨_, h1, h2, h3⟩ := A.chain i j k
  have hh := mul_le_mul_of_nonneg_left ((h1.trans_eq h2).trans h3) (sub_nonneg.mpr (hw k))
  linarith only [hh]

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge
end
