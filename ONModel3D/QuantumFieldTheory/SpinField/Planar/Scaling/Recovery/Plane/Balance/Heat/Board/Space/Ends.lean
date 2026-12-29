module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Path
import Mathlib.Tactic.Ring

/-! Two ways to close a spatial Gram edge. A missing neighbour
identifies its virtual indices except at the prescribed active marks.
Joining two full columns restores every paired nearest-neighbour bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Double Finset
open scoped Classical

variable {n m : ℕ} {w : ℕ+}

def pin (p : Option (Pair n)) (z : Pair n) : ℝ :=
  match p with
  | none => if z.1 = z.2 then 1 else 0
  | some y => if y = z then 1 else 0

def retain (p : Label n m w) (z : Line n m w) : ℝ :=
  ∏ i, ∏ t, pin (p i t) (z i t)

private theorem pin_sum (x : Pair n) (p : Option (Pair n)) :
    (∑ z : Pair n, (Layer.gram n x.1 z.1 * Layer.gram n x.2 z.2) * pin p z) =
      endWeight n p x := by
  cases p with
  | some y =>
    simp [pin,endWeight]
  | none =>
    rw [Fintype.sum_prod_type]
    simp only [pin,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    exact Layer.gram_eq n x.1 x.2

private theorem bond_sum (x y : Pair n) :
    (∑ z : Pair n, (Layer.gram n x.1 z.1 * Layer.gram n x.2 z.2) *
        (Layer.gram n y.1 z.1 * Layer.gram n y.2 z.2)) = parallel n x y := by
  rw [Fintype.sum_prod_type,parallel,bond,bond,← Layer.gram_eq,← Layer.gram_eq,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

theorem attach (x : Line n m w) (p : Label n m w) :
    (∑ z, openEdge x z * retain p z) = cover p x := by
  unfold cover port
  simp only [← pin_sum,Fintype.prod_sum,openEdge,retain,Finset.prod_mul_distrib]

theorem link (x y : Line n m w) :
    (∑ z, openEdge x z * openEdge y z) = Space.join x y := by
  unfold Space.join across
  simp only [← bond_sum,Fintype.prod_sum,openEdge,Finset.prod_mul_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
