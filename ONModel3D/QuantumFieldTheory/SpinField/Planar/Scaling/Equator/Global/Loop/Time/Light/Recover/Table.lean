module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Purify

/-! # Simultaneous purification for a finite table of input vectors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Matrix
open scoped Matrix.Norms.L2Operator
open scoped InnerProductSpace

variable {I K N : Type*} [Fintype I] [Fintype K] [Fintype N]
    [DecidableEq I] [DecidableEq K] [DecidableEq N]

def table (x : N → Wave.Space I K) : Matrix I (N × K) ℂ :=
  Matrix.of fun i p => x p.1 (i,p.2)

omit [DecidableEq N] in
theorem table_distance (x y : N → Wave.Space I K) (X : Matrix I I ℂ) :
    ‖Wave.embed (X * table x - table y)‖ ^ 2 =
      ∑ j, ‖Wave.rows K X (x j) - y j‖ ^ 2 := by
  rw [norm_embed_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [← embed_asMatrix (x j),Wave.rows_embed]
  change _ = ‖Wave.embed (X * asMatrix (x j) - asMatrix (y j))‖ ^ 2
  rw [norm_embed_sum]
  rfl

def piece (Z : Matrix (N × K) (N × K) ℂ) (k j : N) : Matrix K K ℂ :=
  Z.submatrix (Prod.mk k) (Prod.mk j)

theorem piece_le (Z : Matrix (N × K) (N × K) ℂ) (k j : N) : ‖piece Z k j‖ ≤ ‖Z‖ :=
  cut_le Z (fun _ _ h => congrArg Prod.snd h) (fun _ _ h => congrArg Prod.snd h)

omit [DecidableEq N] [DecidableEq I] [DecidableEq K] in
theorem table_trace (x : N → Wave.Space I K) (Z : Matrix (N × K) (N × K) ℂ) :
    ((table x)ᴴ * table x * Z).trace =
      ∑ j, ∑ k, ⟪x j,columns I (piece Z k j) (x k)⟫_ℂ := by
  have he (j k : N) :
      ⟪x j,columns I (piece Z k j) (x k)⟫_ℂ =
      ((asMatrix (x j))ᴴ * asMatrix (x k) * piece Z k j).trace := by
    rw [← embed_asMatrix (x k),columns_embed,← embed_asMatrix (x j),
      Wave.inner_embed,Lift.pairing,Matrix.mul_assoc]
    rfl
  simp only [he,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  rfl

theorem common (x y : N → Wave.Space I K) :
    ∃ X : Matrix I I ℂ, ∃ Z : N → N → Matrix K K ℂ,
      ‖X‖ ≤ 1 ∧ (∀ j k, ‖Z j k‖ ≤ 1) ∧
      (∑ j, ‖Wave.rows K X (x j) - y j‖ ^ 2) +
      (∑ j, ‖Wave.rows K Xᴴ (y j) - x j‖ ^ 2) ≤
      ((∑ j, ∑ k, ⟪x j,columns I (Z j k) (x k)⟫_ℂ) -
       (∑ j, ∑ k, ⟪y j,columns I (Z j k) (y k)⟫_ℂ)).re := by
  obtain ⟨X,Z,hx,hz,h⟩ := purify (table x) (table y)
  rw [table_distance,table_distance,Matrix.sub_mul,Matrix.trace_sub,table_trace,table_trace] at h
  exact ⟨X,fun j k => piece Z k j,hx,fun j k => (piece_le Z k j).trans hz,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
