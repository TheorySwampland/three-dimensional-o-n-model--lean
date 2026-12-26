module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Definition

/-! A marked dose adds two legs. Its square of the spin unit is
exactly the additional factor in the normalized word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Replica
open Free (Dose Legs)

variable {K : Type}

theorem marked_eq (ν : State) (z : UnitFn) (n : ℕ) (f : K → Dose) (s : Finset K)
    (P N : Legs) :
    marked ν z n f s P N = fun i =>
      (spinUnit z n ^ (P.length + N.length) * spinUnit z n ^ 2) *
        ∑ l : Bool, Layer.read ν f s ((l,i)::P) ((!l,i)::N) := by
  funext i
  have he : P.length + 1 + (N.length + 1) = P.length + N.length + 2 := by omega
  simp only [marked, scaled, List.length_cons, he, ← Finset.mul_sum]
  rw [pow_add]

theorem scaled_advance (ν : State) (z : UnitFn) (n : ℕ) (D : K → Zone) (t : K → ℝ)
    (s : Finset K) (j : K) (P N : Legs) :
    spinUnit z n ^ (P.length + N.length) * Layer.advance ν (fields D z n t) s j P N =
      scaled ν z n (fields D z n t) s P N +
        t j * (D j).sum n (marked ν z n (fields D z n t) s P N) := by
  rw [(D j).advance_eq ν (fields D z n t) s j P N (z := z) (n := n) (t := t j) rfl,
    mul_add, marked_eq, Zone.sum_const_mul, scaled]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
