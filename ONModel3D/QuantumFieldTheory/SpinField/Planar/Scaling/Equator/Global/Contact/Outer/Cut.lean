module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Cut.Spectral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Cut.Square
import Mathlib.Tactic.Linarith

/-! Discarding the high singular rows in a Kosaki test at one resolvent parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Cut

open Matrix
open UniqueCFT.Entropy.Kosaki
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℝ} {t K E : ℝ}

theorem low (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hr : ρ.trace = 1)
    (ht : 0 < t) {Y : Matrix ι ι ℝ} (hY : ‖Y‖ ≤ K) : objective ρ σ t Y ≤ 2*K := by
  have hK := (norm_nonneg _).trans hY
  have hy : (Yᵀ*Y).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Y
  have hn : ‖Yᵀ*Y‖ ≤ K^2 := by
    rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose_mul_self,← sq]
    exact sq_le_sq₀ (norm_nonneg _) hK |>.mpr hY
  have h₁ := positive hρ (below hy hn)
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_smul,hr,
    smul_eq_mul,mul_one] at h₁
  have hsym : (ρ*Yᵀ).trace = (ρ*Y).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose,
      show ρᵀ = ρ by simpa only [conjTranspose_eq_transpose_of_trivial] using hρ.isHermitian.eq,
      trace_mul_comm]
  have h₂ := square hρ (K • (1 : Matrix ι ι ℝ) - Y)
  simp only [transpose_sub,transpose_smul,transpose_one,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,trace_sub,trace_smul,
    smul_eq_mul,hr,hsym] at h₂
  have h₃ := square hσ Yᵀ
  rw [transpose_transpose] at h₃
  unfold objective
  rcases hK.eq_or_lt with hk | hk
  · have he : Y = 0 := norm_le_zero_iff.mp (hY.trans_eq hk.symm)
    simp [hk.symm,he]
  have hl : (ρ*Y).trace ≤ K := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [h₁,h₂]
  linarith only [hl,mul_nonneg ht.le (square hρ Y),h₃]

theorem bound (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (ht : 0 < t) (hK : 0 < K)
    (h : ∀ P : Matrix ι ι ℝ, Pᵀ = P → P*P=P →
      (ρ*P).trace ≤ t*K^2*(σ*P).trace + E) (X : Matrix ι ι ℝ) :
    ∃ Y : Matrix ι ι ℝ, ‖Y‖ ≤ K ∧ objective ρ σ t X ≤ objective ρ σ t Y + E/t := by
  obtain ⟨P,hp,hi,hc,hs,hn⟩ := truncate X K
  let A := X*Xᵀ
  change P*A = A*P at hc
  let Y := (1-P)*X
  have hb : Y*Yᵀ = A-P*A := by
    have hh : P*A*P = P*A := by rw [Matrix.mul_assoc,← hc,← Matrix.mul_assoc,hi]
    unfold Y
    rw [transpose_mul,transpose_sub,transpose_one,hp,← Matrix.mul_assoc,
      Matrix.mul_assoc (1-P) X Xᵀ]
    change (1-P)*A*(1-P) = _
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,hh,
      ← hc,sub_self,sub_zero]
  have ha : Yᵀ*Y = Xᵀ*X - (P*X)ᵀ*(P*X) := by
    have hq : (1-P)*(1-P) = 1-P := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,hi,sub_self,sub_zero]
    unfold Y
    rw [transpose_mul,transpose_sub,transpose_one,hp,← Matrix.mul_assoc,
      Matrix.mul_assoc Xᵀ (1-P) _,hq,transpose_mul,hp,← Matrix.mul_assoc (Xᵀ*P),
      Matrix.mul_assoc Xᵀ P P,hi,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
  refine ⟨Y,?_,?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) hK.le,sq,← l2_opNorm_conjTranspose Y,
      ← l2_opNorm_conjTranspose_mul_self,conjTranspose_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,hb]
    exact hn
  have h₂ := positive hσ hs
  rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul] at h₂
  have h₃ := crossed hρ ht P X hp hi
  have h₄ := h P hp hi
  rw [objective,objective,hb,ha,show Y = X-P*X by rw [show Y = (1-P)*X from rfl, Matrix.sub_mul, Matrix.one_mul],
    Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub]
  rw [le_div_iff₀ ht] at h₃
  rw [← sub_le_iff_le_add',le_div_iff₀ ht]
  unfold A
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left h₂ ht.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Cut
end
