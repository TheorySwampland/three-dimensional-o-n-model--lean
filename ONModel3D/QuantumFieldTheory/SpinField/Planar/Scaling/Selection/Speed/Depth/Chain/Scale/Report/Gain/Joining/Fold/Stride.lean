module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag

/-! The k residue classes are consecutive projections of the same
sequence. The two projections at the ends of the period differ by
the first entry and the half-weight delay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network
open scoped Topology Ring
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {k d : ℕ}

theorem stride_advance (hd : d < k) (v : Flow.Seq E) :
    stride k d (advance k v) = stride k (d+1) v := by
  ext1 i
  have h : (i*k+d)%k = d := by
    rw [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt hd]
  rw [stride_apply,advance_apply,stride_apply,h,Nat.add_assoc,
    show gain d k = 1 from ite_eq_right hd.ne,one_smul]

theorem stride_start (hk : k ≠ 0) (v : Flow.Seq E) (i : ℕ) :
    stride k 0 v i = v (i*k) := by
  rw [stride_apply,show gain 0 k = 1 from ite_eq_right hk.symm,one_smul,Nat.add_zero]

theorem stride_end (k : ℕ) (v : Flow.Seq E) (i : ℕ) :
    stride k k v i = (2:ℝ) • v ((i+1)*k) := by
  rw [stride_apply,show gain k k = 2 from ite_eq_left rfl,Nat.succ_mul]

theorem stride_split (hk : k ≠ 0) (v : Flow.Seq E) :
    stride k 0 v = inject (v 0) + delay (stride k k v) := by
  ext1 i
  rw [stride_start hk]
  cases i with
  | zero => rw [Nat.zero_mul]; exact (add_zero (v 0)).symm
  | succ i =>
    change _ = (0:E) + (1/2:ℝ) • stride k k v i
    rw [zero_add,stride_end,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
