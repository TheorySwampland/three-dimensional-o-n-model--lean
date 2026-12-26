module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Ghost
import Mathlib.Tactic

/-! The three equal pairings of three legs at the fixed ghost site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}

theorem ghost_pair (A : I → I → ℝ) (c x : I → ℝ) :
    Wick.pair (ghost A c) none none (extend x) = mass A c x := by
  have h := Wick.kernel_self (J := ghost A c) (extend x) none
  rw [Wick.kernel, div_eq_iff (Wick.partition_pos _).ne'] at h
  simpa only [extend, one_pow, one_mul, mass] using h

theorem ghost_leg (hs : ∀ i j, A i j = A j i) (k : Option I) (x : I → ℝ) :
    3 * Wick.four (ghost A c) k none none none (extend x) =
      Wick.pair (ghost A c) k none (extend x) := by
  have he (s : Option I → ℤˣ) :
      Wick.signed s (extend x) none * Wick.signed s (extend x) none = 1 := by
    simpa only [Wick.signed, extend, mul_one] using Wick.sq_sign s none
  have h := Wick.average_four (ghost_symm hs c) k none none none (extend x)
  simp only [Wick.pair, Wick.average, he, mul_one] at h ⊢
  linarith

theorem ghost_leg_left (hs : ∀ i j, A i j = A j i) (k : Option I) (x : I → ℝ) :
    3 * Wick.four (ghost A c) none none k none (extend x) =
      Wick.pair (ghost A c) k none (extend x) := by
  rw [Wick.four_swap (ghost_symm hs c), ghost_leg hs]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
