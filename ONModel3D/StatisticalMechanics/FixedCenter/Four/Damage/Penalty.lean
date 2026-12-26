module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage.Replace

/-! One multiplicative penalty works on both bonds of a branch. It is
zero away from the replaced centers and their neighboring spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage

open Finset Four.Stream
open Leaf (Side)
open Five.Angular (Z F)
open Moderate.Exchange (tableGain)

variable {N : ℕ+} {V E : Type} {m : ℕ} {C R s : ℝ} {I : Finset E}

variable (G : Graph N V E) {x y : World N V E m} {i : Side E}

def gap (s : ℝ) (i : Side E) (q : Snapshot N V E) (y : World N V E m) :=
  loss (center i q.1) (radius G s i q) (Real.log (vertex G i y.1)) (Real.log (center i y.1))

variable [DecidableEq V] [DecidableEq E]

def penalty (I : Finset E) (s : ℝ) (j : ℕ) (x y : World N V E m) (i : Side E) :=
  if hit G I i then gap G s i (now x j) y else 0

theorem bonds_gap (I : Finset E) (hs : 0 < s) (j : ℕ) (x y : World N V E m)
    (hy : Positive G y) (i : Side E)
    (hT : 1/2 ≤ radius G s i (now (Fill.replaceWorld G I x y) j)) (o : Bool) :
    bonds G s (now x j) (i,o) * Real.exp (-(gap G s i (now x j) y)) ≤
      bonds G s (now (Fill.replaceWorld G I x y) j) (i,o) := by
  cases o
  · rw [bonds_c, bonds_c]
    exact central_factor hs (norm_nonneg _) (norm_nonneg _) hT _ _
  rw [bonds_k, bonds_k]
  exact terminal_factor (hy.1 _) (hy.2 _) (norm_nonneg _) (vertex_le G _ _)
    (norm_nonneg _) (norm_nonneg _) (vertex_cases G I x y i) (center_cases G I x y i) hT

theorem bonds_penalty (I : Finset E) (hs : 0 < s) (j : ℕ) (x y : World N V E m)
    (hy : Positive G y) (hT : ∀ i, 1/2 ≤ radius G s i (now (Fill.replaceWorld G I x y) j))
    (a : Leaf.Bond E) :
    bonds G s (now x j) a * Real.exp (-(penalty G I s j x y a.1)) ≤
      bonds G s (now (Fill.replaceWorld G I x y) j) a := by
  rcases a with ⟨i,o⟩
  by_cases hi : hit G I i
  · rw [penalty, ite_eq_left hi]
    exact bonds_gap G I hs j x y hy i (hT i) o
  rw [penalty, ite_eq_right hi, neg_zero, Real.exp_zero, mul_one, bonds_same G x y j s hi o]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage
end
