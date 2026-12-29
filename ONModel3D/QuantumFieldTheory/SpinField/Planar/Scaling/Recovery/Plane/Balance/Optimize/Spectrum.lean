module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Definition
public import UniqueCFT.Entropy.SSA.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The tangent of log trace along a spectral scaling dominates
the log trace itself. This is the scalar inequality for the logarithm
applied in the eigenbasis of the weight. The density may be singular. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize

open Matrix
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
open UniqueCFT.Entropy.SSA (Resolution)

variable {I : Type} [Fintype I] [DecidableEq I] {L : ℝ} {h x y : Matrix I I ℝ}
variable {P : Matrix I I ℝ}

def spectral (d : Resolution h) (f : I → ℝ) := d.U * diagonal f * d.Uᵀ

def logarithm (d : Resolution h) := spectral d (fun i => Real.log (d.val i))

theorem spectral_mul (d : Resolution h) (f g : I → ℝ) :
    spectral d f * spectral d g = spectral d (fun i => f i * g i) := by
  simp only [spectral,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ d.Uᵀ d.U,d.left,Matrix.mul_one,
    Matrix.mul_assoc _ (diagonal f),diagonal_mul_diagonal]

theorem spectral_sqrt (d : Resolution h) :
    CFC.sqrt h = spectral d (fun i => Real.sqrt (d.val i)) := by
  apply CFC.sqrt_unique
  · simp only [spectral_mul,Real.mul_self_sqrt (d.nonneg _)]
    exact d.factor.symm
  · unfold spectral
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact ((PosSemidef.diagonal (fun _ => Real.sqrt_nonneg _)).mul_mul_conjTranspose_same _).nonneg

private theorem spectral_trace (d : Resolution h) (f : I → ℝ) (P : Matrix I I ℝ) :
    (P * spectral d f).trace = ∑ i, f i * (d.Uᵀ * P * d.U) i i := by
  rw [spectral,← Matrix.mul_assoc P,← Matrix.mul_assoc P,Matrix.mul_assoc (P*d.U),
    trace_mul_comm (P*d.U),Matrix.mul_assoc]
  simp only [trace,diag_apply,diagonal_mul,Matrix.mul_assoc]

private theorem weights (d : Resolution h) (hp : P.PosSemidef) (ht : P.trace = 1) :
    (∀ i, 0 ≤ (d.Uᵀ * P * d.U) i i) ∧ ∑ i, (d.Uᵀ * P * d.U) i i = 1 := by
  constructor
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact fun _ => (hp.conjTranspose_mul_mul_same _).diag_nonneg
  · change (d.Uᵀ * P * d.U).trace = _
    rw [trace_mul_cycle,d.right,Matrix.one_mul,ht]

theorem trace_pos (d : Resolution h) (hd : ∀ i, 0 < d.val i)
    (hp : P.PosSemidef) (ht : P.trace = 1) : 0 < (P*h).trace := by
  obtain ⟨hw,hs⟩ := weights d hp ht
  rw [trace_mul_comm,d.trace_mul]
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hd i).le (hw i)) ?_
  have hm : ∃ i, 0 < (d.Uᵀ * P * d.U) i i := by
    by_contra! he
    have hl := Finset.sum_nonpos (s := Finset.univ) (fun i _ => he i)
    rw [hs] at hl
    exact one_pos.not_ge hl
  obtain ⟨i,hi⟩ := hm
  exact ⟨i,Finset.mem_univ _,mul_pos (hd i) hi⟩

private theorem tangent {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    Real.log m * x + x - m ≤ x * Real.log x := by
  have he := Real.log_le_sub_one_of_pos (div_pos hm hx)
  rw [Real.log_div hm.ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at he
  linarith only [he]

theorem trace_tangent (d : Resolution h) (hd : ∀ i, 0 < d.val i)
    (hp : P.PosSemidef) (ht : P.trace = 1) :
    Real.log (P*h).trace ≤ (P * (CFC.sqrt h * logarithm d * CFC.sqrt h)).trace /
      (P*h).trace := by
  have hm := trace_pos d hd hp ht
  obtain ⟨hw,hs⟩ := weights d hp ht
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_right (tangent hm (hd i)) (hw i))
  simp only [sub_mul,add_mul,mul_assoc (G := ℝ),Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,hs,mul_one,← d.trace_mul P,trace_mul_comm h P,add_sub_cancel_right] at he
  rw [le_div_iff₀ hm,spectral_sqrt d,logarithm,spectral_mul,spectral_mul,spectral_trace]
  refine he.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [mul_right_comm (Real.sqrt (d.val i)) _ (Real.sqrt (d.val i)),
    Real.mul_self_sqrt (d.nonneg i),mul_assoc (G := ℝ)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize
end
