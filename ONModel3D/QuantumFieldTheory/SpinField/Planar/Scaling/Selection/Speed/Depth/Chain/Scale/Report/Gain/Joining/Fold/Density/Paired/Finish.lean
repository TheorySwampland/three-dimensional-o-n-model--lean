module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Payment

/-! Return the determinant to the unweighted norm. The two estimates at the same depth use one common terminal area. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired

open Finset Real WordJet
open scoped Classical

variable {ε B G L M : ℝ} {j n k : ℕ} {u v a b : Direction}

structure Result (k j n : ℕ) (ε B H M L : ℝ) (u v a b : Direction) : Prop where
  first : testNorm k 1 u ≤ exp (H*j)
  second : testNorm k 1 v ≤ exp (H*j)
  inserted : testNorm k 1 a ≤ exp (H*j)
  plain : testNorm k 1 b ≤ exp (H*j)
  difference : testNorm k 1 (u*b - v*a) ≤ exp (8*ε*j)*B^n*L + exp (-M*j)

theorem leading (hb : 1 ≤ B) (hn : 0 ≤ L) (hh : 4 ≤ exp (3*ε*j)) (n : ℕ) :
    exp (ε*j)*(exp (ε*j)*B^n*exp (3*ε*j)*(4*L)) ≤ exp (8*ε*j)*B^n*L := by
  have : 0 ≤ B := zero_le_one.trans hb
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh hn)
    (by positivity : 0 ≤ exp (ε*j)*B^n*exp (3*ε*j))) (exp_pos _).le).trans_eq ?_
  rw [show 8*ε*j = ε*j+ε*j+3*ε*j+3*ε*j by ring]
  simp only [Real.exp_add]
  ring

theorem Tested.finish
    (h : Tested k (Arm.test ε k j) (exp (G*j)) (exp (ε*j)*B^n) (exp (3*ε*j))
      (exp (-demand B G M*j)) u v a b L)
    (hj : 1 ≤ j) (he : 0 < ε) (he' : ε ≤ 1)
    (hB : 1 ≤ B) (hn : n ≤ j) (hl : 0 ≤ L) (hh : 4 ≤ exp (3*ε*j)) :
    Result k j n ε B (total B G) M L u v a b := by
  have hy : exp (3*ε*j) ≤ exp ((B+3)*j) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [he',hB]) (Nat.cast_nonneg _))
  refine ⟨individual hj he he' (packet he' hB hn) h.first,
    individual hj he he' (packet he' hB hn) h.second,
    individual hj he he' hy h.inserted,individual hj he he' hy h.plain,?_⟩
  refine (Expense.restore he k j _).trans
    ((mul_le_mul_of_nonneg_left h.difference (exp_pos _).le).trans ?_)
  rw [mul_add,mul_add]
  exact add_le_add (leading hB hl hh n) (tail hj he' hB hn G M)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired
end
