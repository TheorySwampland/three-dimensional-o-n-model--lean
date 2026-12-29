module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Amplitude
import Mathlib.Tactic.Ring

/-! The inactive words join the active pieces by two simultaneous
copies of the transfer. Closing the remaining active labels gives
the whole thermal trace, including both gaps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time

open Matrix Finset
open scoped Kronecker

variable {I J K O : Type} [Fintype J] [Fintype K] [Fintype O]
    (V : Matrix (I × K) (J × J) ℝ) (U : O → Matrix J J ℝ)

private theorem flatten (X Y W : Matrix J J ℝ) :
    (X * W * Yᵀ * Wᵀ).trace =
      ∑ a, ∑ b, ∑ d, ∑ c, W a d * W b c * (X a b * Y d c) := by
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs =>
    arg 2
    ext d
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun c _ => ?_
  ring

theorem density_eq : density V U = sew (edge V) (reflected U ⊗ₖ reflected U) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [density_entry,flatten]
  simp only [sew,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,
    kronecker_apply,channel_entry]

variable [Fintype I] [DecidableEq J]
    {T : Matrix (J × J) (J × J) ℝ} {L g : ℕ}

omit [Fintype J] [DecidableEq J] in
theorem channels :
    (∑ i, channel V i i) = reflected (fun y : I × K => panel V y.1 y.2) := by
  simp only [channel,reflected,Fintype.sum_prod_type]

omit [DecidableEq J] in
theorem trace_density :
    (density V U).trace = ((∑ i, channel V i i) * reflected U *
      (∑ i, channel V i i)ᵀ * (reflected U)ᵀ).trace := by
  conv_lhs => simp only [trace,diag_apply,Fintype.sum_prod_type]
  simp only [density_entry,transpose_sum,Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  rw [Finset.sum_comm]

theorem trace_eq (hT : T.IsHermitian)
    (hV : reflected (fun y : I × K => panel V y.1 y.2) = T^L)
    (hU : reflected U = T^g) :
    (density V U).trace = (T^(2*L+2*g)).trace := by
  have he (m : ℕ) : (T^m)ᵀ = T^m := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (hT.pow m).eq
  rw [trace_density,channels,hV,hU,he L,he g,← pow_add,← pow_add,← pow_add,
    show L+g+L+g=2*L+2*g by omega]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time
