module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Positive

/-! Reattaching one common positive conditional row preserves the distance between the two signed past marginals exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Finset WordJet
open Magnetic.Word.Switch (Record error loss Bound)
open scoped Classical

variable {Y I J Ω : Type} [Fintype Y] [Fintype I] [Fintype J] [Fintype Ω]
    {δ T K : ℝ} {d : ℕ}

def joined (p q : Record Y I J) (a : Y × J → ℝ) :=
  fun x : Y × I × J => q.adjoin p x * a (x.1,x.2.2)

theorem carry (p q q' : Record Y I J) (a a' : Y × J → ℝ) :
    gap (joined p q a) (joined p q' a') =
      gap (mass q.past a) (mass q'.past a') := by
  simp only [gap,Fintype.sum_prod_type,joined,Switch.Record.adjoin,mass]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_right_comm (q.past (y,j)) _ (a (y,j)),
    mul_right_comm (q'.past (y,j)) _ (a' (y,j)),← sub_mul,abs_mul,
    abs_of_nonneg (p.post_nonneg _),← mul_sum,p.post_one,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
