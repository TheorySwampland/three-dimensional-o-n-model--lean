module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Cut.Square
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! # Product compression of a binary test

The discarded part is paid for by the two actual marginal weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Tail

open Matrix UniqueCFT.Entropy
open scoped Kronecker MatrixOrder

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem trace_mono_right {D E F : Matrix I I ℝ} (hD : D.PosSemidef) (h : E ≤ F) :
    (D * E).trace ≤ (D * F).trace := by
  have hp := Cut.positive hD (Matrix.le_iff.mp h)
  rwa [Matrix.mul_sub, trace_sub, sub_nonneg] at hp

theorem trace_mono_left {D E F : Matrix I I ℝ} (hE : E.PosSemidef) (h : D ≤ F) :
    (D * E).trace ≤ (F * E).trace := by
  rw [trace_mul_comm D E, trace_mul_comm F E]
  exact trace_mono_right hE h

theorem state_le_one {D : Matrix I I ℝ} (hD : D.PosSemidef) (ht : D.trace = 1) :
    D ≤ 1 := by
  let R := SSA.Resolution.spectral hD
  have hv (i : I) : R.val i ≤ 1 := by
    rw [← ht, trace_eq hD.isHermitian]
    exact Finset.single_le_sum (fun j _ => R.nonneg j) (Finset.mem_univ i)
  rw [Matrix.le_iff, show 1 - D = R.U * diagonal (fun i => 1 - R.val i) * R.Uᵀ by
    rw [← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul, ← R.factor]
    change 1 - D = R.U * 1 * R.Uᵀ - D
    rw [Matrix.mul_one, R.right], ← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (hv i)).mul_mul_conjTranspose_same R.U

omit [DecidableEq I] in
theorem projection_nonneg {P : Matrix I I ℝ} (hP : Pᵀ = P) (hp : P * P = P) :
    P.PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, hP, hp] using
    posSemidef_conjTranspose_mul_self P

theorem complement_nonneg {P : Matrix I I ℝ} (hP : Pᵀ = P) (hp : P * P = P) :
    (1 - P).PosSemidef := by
  apply projection_nonneg
  · rw [transpose_sub, transpose_one, hP]
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hp, sub_self, sub_zero]

theorem compress_trace {D E P H : Matrix I I ℝ} (hD : D.PosSemidef) (ht : D.trace = 1)
    (hE : E.PosSemidef) (he : E ≤ 1) (hP : Pᵀ = P) (hp : P * P = P) (hH : P ≤ H) :
    (D * E).trace ≤ 2 * (H * E).trace + 2 * (D * (1 - P)).trace := by
  let Q := (1 : Matrix I I ℝ) - P
  have hQ : Qᵀ = Q := by
    change (1 - P)ᵀ = 1 - P
    rw [transpose_sub, transpose_one, hP]
  have hq : Q * Q = Q := by
    dsimp only [Q]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hp, sub_self, sub_zero]
  have gram (X : Matrix I I ℝ) : (Xᵀ * E * X).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hE.conjTranspose_mul_mul_same X
  have g := gram (P - Q)
  rw [transpose_sub, hP, hQ] at g
  have hg : E ≤ (P * E * P + Q * E * Q) + (P * E * P + Q * E * Q) := by
    rw [Matrix.le_iff, show P * E * P + Q * E * Q + (P * E * P + Q * E * Q) - E =
      (P - Q) * E * (P - Q) by dsimp only [Q]; noncomm_ring]
    exact g
  have h' := trace_mono_right hD hg
  simp only [Matrix.mul_add, trace_add] at h'
  have h₁ : (D * (P * E * P)).trace ≤ (H * E).trace := by
    have hDP : P * D * P ≤ P := by
      have hg := (Matrix.le_iff.mp (state_le_one hD ht)).mul_mul_conjTranspose_same P
      rw [conjTranspose_eq_transpose_of_trivial, hP, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, hp] at hg
      exact Matrix.le_iff.mpr hg
    rw [← Matrix.mul_assoc D, trace_mul_comm (D * (P * E)) P]
    simpa only [Matrix.mul_assoc] using trace_mono_left hE (hDP.trans hH)
  have h₂ : (D * (Q * E * Q)).trace ≤ (D * Q).trace := by
    refine trace_mono_right hD (Matrix.le_iff.mpr ?_)
    have hg := (Matrix.le_iff.mp he).mul_mul_conjTranspose_same Q
    rw [conjTranspose_eq_transpose_of_trivial, hQ, Matrix.mul_sub Q, Matrix.sub_mul,
      Matrix.mul_one, hq] at hg
    exact hg
  change (D * E).trace ≤ 2 * (H * E).trace + 2 * (D * Q).trace
  linarith only [h', h₁, h₂]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem tensor_mono {A A' : Matrix I I ℝ} {B B' : Matrix J J ℝ}
    (hA : A.PosSemidef) (hB' : B'.PosSemidef) (ha : A ≤ A') (hb : B ≤ B') :
    A ⊗ₖ B ≤ A' ⊗ₖ B' := by
  rw [Matrix.le_iff, show A' ⊗ₖ B' - A ⊗ₖ B =
    (A' - A) ⊗ₖ B' + A ⊗ₖ (B' - B) by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]
      ring]
  exact ((Matrix.le_iff.mp ha).kronecker hB').add (hA.kronecker (Matrix.le_iff.mp hb))

theorem tensor_discard {D : Matrix (I × J) (I × J) ℝ}
    {P : Matrix I I ℝ} {Q : Matrix J J ℝ}
    (hD : D.PosSemidef) (hP : Pᵀ = P) (hp : P * P = P) (hQ : Qᵀ = Q) (hq : Q * Q = Q) :
    (D * (1 - P ⊗ₖ Q)).trace ≤
      (traceRight D * (1 - P)).trace + (traceLeft D * (1 - Q)).trace := by
  have h : 1 - P ⊗ₖ Q ≤ (1 - P) ⊗ₖ (1 : Matrix J J ℝ) + (1 : Matrix I I ℝ) ⊗ₖ (1 - Q) := by
    rw [Matrix.le_iff, ← one_kronecker_one, show
      ((1 - P) ⊗ₖ (1 : Matrix J J ℝ) + (1 : Matrix I I ℝ) ⊗ₖ (1 - Q)) -
          ((1 : Matrix I I ℝ) ⊗ₖ (1 : Matrix J J ℝ) - P ⊗ₖ Q) =
        (1 - P) ⊗ₖ (1 - Q) by
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]
          ring]
    exact (complement_nonneg hP hp).kronecker (complement_nonneg hQ hq)
  have ht := trace_mono_right hD h
  rwa [Matrix.mul_add, trace_add, trace_mul_kronecker_one, ← trace_traceLeft
    (D * ((1 : Matrix I I ℝ) ⊗ₖ (1 - Q))), traceLeft_mul_one_kronecker] at ht

theorem compress_pair {D E : Matrix (I × J) (I × J) ℝ}
    {P A : Matrix I I ℝ} {Q B : Matrix J J ℝ} {L : ℝ}
    (hD : D.PosSemidef) (ht : D.trace = 1) (hE : E.PosSemidef) (he : E ≤ 1)
    (hB : B.PosSemidef) (hP : Pᵀ = P) (hp : P * P = P)
    (hQ : Qᵀ = Q) (hq : Q * Q = Q) (ha : P ≤ Real.exp L • A) (hb : Q ≤ Real.exp L • B) :
    (D * E).trace ≤ 2 * Real.exp (2 * L) * ((A ⊗ₖ B) * E).trace +
      2 * ((traceRight D * (1 - P)).trace + (traceLeft D * (1 - Q)).trace) := by
  have h := tensor_mono (projection_nonneg hP hp) (hB.smul (Real.exp_pos L).le) ha hb
  rw [smul_kronecker, kronecker_smul, smul_smul, ← Real.exp_add, ← two_mul] at h
  have ht' := compress_trace hD ht hE he
    (P := P ⊗ₖ Q) (by rw [← kroneckerMap_transpose, hP, hQ])
    (by rw [← mul_kronecker_mul, hp, hq]) h
  simp only [Matrix.smul_mul, trace_smul, smul_eq_mul] at ht'
  rw [← mul_assoc (2 : ℝ)] at ht'
  exact ht'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (tensor_discard hD hP hp hQ hq) (by norm_num : (0 : ℝ) ≤ 2)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Tail
end
