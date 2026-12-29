module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Sum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Feature.Finite

/-! A summable expansion on one side of a Gram factor gives an exact
finite rank-one expansion with bounded coordinates on that side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem row_sq_le_one {L : Type} [Fintype L] (W : Matrix L I ℝ)
    (hW : ‖W‖ ≤ 1) (l : L) : ∑ j, (W l j)^2 ≤ 1 := by
  classical
  let e : EuclideanSpace ℝ L := PiLp.single 2 l 1
  have he : ‖e‖ = 1 := by simp only [e,PiLp.norm_single,norm_one]
  have hrow : Wᵀ *ᵥ e = W l := by
    change Wᵀ *ᵥ (PiLp.single 2 l (1 : ℝ)).ofLp = W l
    rw [PiLp.ofLp_single,mulVec_single_one]
    rfl
  have h : ‖(EuclideanSpace.equiv I ℝ).symm (W l)‖ ≤ 1 := calc
    _ ≤ ‖Wᵀ‖ * ‖e‖ := by rw [← hrow]; exact (Wᵀ).l2_opNorm_mulVec e
    _ ≤ 1 := by
      rw [he,mul_one,← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
      exact hW
  have hs := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h
  rw [EuclideanSpace.real_norm_sq_eq,one_pow] at hs
  exact hs

theorem feature (B : Matrix I I ℝ) (c : ℕ × ℕ → ℝ) (f : ℕ × ℕ → I → ℝ) {C : ℝ}
    (hgram : ∀ i j, HasSum (fun k => ((c k)^2 • vecMulVec (f k) (f k)) i j) ((B*Bᵀ) i j))
    (hf : ∀ k i, |f k i| ≤ 1) (hc : ∀ k, 0 ≤ c k) (hC : HasSum c C) :
    ∃ (L : Type) (_ : Fintype L) (a : L → ℝ) (u v : L → I → ℝ),
      (∀ l, 0 ≤ a l) ∧ (∑ l, a l) ≤ C+1 ∧ (∀ l i, |u l i| ≤ 1) ∧
      (∀ l, ∑ j, (v l j)^2 ≤ 1) ∧ B = ∑ l, a l • vecMulVec (u l) (v l) := by
  classical
  obtain ⟨L,inst,a,u,ha,hbound,hu,hG⟩ := finite_feature_gram (B*Bᵀ) c f hgram hf hc hC
  let _ : Fintype L := inst
  let T : Matrix I L ℝ := Matrix.of (fun i l => a l * u l i)
  have hT : (Tᵀ)ᵀ * Tᵀ = (Bᵀ)ᵀ * Bᵀ := by
    rw [transpose_transpose,transpose_transpose,hG]
    ext i j
    simp only [Matrix.mul_apply,Matrix.sum_apply,transpose_apply,T,of_apply,Matrix.smul_apply,
      smul_eq_mul,vecMulVec_apply]
    exact Finset.sum_congr rfl fun l _ => by ring
  obtain ⟨U,hU,hTU⟩ := rectangular_polar Tᵀ
  obtain ⟨V,hV,hBV⟩ := rectangular_polar Bᵀ
  have ht : T * U = CFC.sqrt (B*Bᵀ) := by
    have h := rectangular_polar_back Tᵀ U hU hTU
    rw [hT,transpose_transpose] at h
    simpa only [transpose_mul,transpose_transpose,sqrt_symmetric] using congrArg Matrix.transpose h
  have hb : B = CFC.sqrt (B*Bᵀ) * Vᵀ := by
    simpa only [transpose_mul,transpose_transpose,sqrt_symmetric] using
      (congrArg Matrix.transpose hBV).symm
  let W := U * Vᵀ
  have hV' : ‖Vᵀ‖ ≤ 1 := by rwa [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
  have hW : ‖W‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hU).trans hV')
  refine ⟨L,inst,a,u,W,ha,hbound,hu,row_sq_le_one W hW,?_⟩
  calc
    B = T * W := by
      change B = T * (U * Vᵀ)
      rw [← Matrix.mul_assoc,ht]
      exact hb
    _ = ∑ l, a l • vecMulVec (u l) (W l) := by
      ext i j
      simp only [Matrix.mul_apply,Matrix.sum_apply,T,of_apply,Matrix.smul_apply,
        smul_eq_mul,vecMulVec_apply,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end
