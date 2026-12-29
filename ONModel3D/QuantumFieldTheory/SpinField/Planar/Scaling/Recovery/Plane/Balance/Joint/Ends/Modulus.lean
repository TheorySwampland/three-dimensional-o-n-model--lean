module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Kronecker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Transport.Gram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Positive caps for the symmetric part of each tensor term in the
end expansion. The caps preserve the Hilbert–Schmidt unit bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends

open Matrix
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

def cap (X : Matrix I I ℝ) : Matrix I I ℝ :=
  (1/2:ℝ) • (CFC.sqrt (Xᵀ*X) + CFC.sqrt (X*Xᵀ))

theorem cap_nonneg (X : Matrix I I ℝ) : 0 ≤ cap X :=
  (((CFC.sqrt_nonneg (Xᵀ*X)).posSemidef.add
    (CFC.sqrt_nonneg (X*Xᵀ)).posSemidef).smul (by norm_num)).nonneg

theorem cap_unit {X : Matrix I I ℝ} (hx : (Xᵀ*X).trace = 1) :
    ((cap X)ᵀ * cap X).trace ≤ 1 := by
  let U := CFC.sqrt (Xᵀ*X)
  let V := CFC.sqrt (X*Xᵀ)
  have hu : Uᵀ = U := sqrt_symmetric _
  have hv : Vᵀ = V := sqrt_symmetric _
  have hXp : 0 ≤ Xᵀ*X := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_conjTranspose_mul_self X).nonneg
  have hXq : 0 ≤ X*Xᵀ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_self_mul_conjTranspose X).nonneg
  have hu' : (U*U).trace = 1 := by
    rw [show U*U = Xᵀ*X from CFC.sqrt_mul_sqrt_self _ hXp,hx]
  have hv' : (V*V).trace = 1 := by
    rw [show V*V = X*Xᵀ from CFC.sqrt_mul_sqrt_self _ hXq,trace_mul_comm X,hx]
  have hp : 0 ≤ ((U-V)*(U-V)).trace := by
    have h := (posSemidef_conjTranspose_mul_self (U-V)).trace_nonneg
    rwa [conjTranspose_eq_transpose_of_trivial,transpose_sub,hu,hv] at h
  have hsum : ((U+V)*(U+V)).trace ≤ 4 := by
    simp only [mul_sub,sub_mul,trace_sub,hu',hv'] at hp
    simp only [mul_add,add_mul,trace_add,hu',hv']
    linarith only [hp]
  let W := (1/2:ℝ) • (U+V)
  change (Wᵀ*W).trace ≤ 1
  simp only [W,transpose_smul,transpose_add,hu,hv,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul]
  linarith only [hsum]

omit [Fintype I] [DecidableEq I] in
private theorem scale_le {S R : Matrix I I ℝ} (hR : 0 ≤ R) (hSR : S ≤ R)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : r • S ≤ R := by
  apply Matrix.le_iff.mpr
  have he : R-r•S = (1-r)•R + r•(R-S) := by
    rw [sub_smul,one_smul,smul_sub,sub_add_sub_cancel]
  rw [he]
  exact ((hR.posSemidef.smul (sub_nonneg.mpr hr')).add ((Matrix.le_iff.mp hSR).smul hr))

theorem term (X Y : Matrix I I ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    t • (X ⊗ₖ Y + (X ⊗ₖ Y)ᵀ) ≤ (4:ℝ) • (cap X ⊗ₖ cap Y) := by
  let T := X ⊗ₖ Y
  let A := CFC.sqrt (Xᵀ*X)
  let B := CFC.sqrt (X*Xᵀ)
  let C := CFC.sqrt (Yᵀ*Y)
  let D := CFC.sqrt (Y*Yᵀ)
  have hg (W : Matrix I I ℝ) : 0 ≤ Wᵀ*W ∧ 0 ≤ W*Wᵀ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact ⟨(posSemidef_conjTranspose_mul_self W).nonneg,
      (posSemidef_self_mul_conjTranspose W).nonneg⟩
  have hT₁ : CFC.sqrt (Tᵀ*T) = A ⊗ₖ C := by
    simp only [T,← kroneckerMap_transpose,← mul_kronecker_mul,sqrt_kron (hg X).1 (hg Y).1,A,C]
  have hT₂ : CFC.sqrt (T*Tᵀ) = B ⊗ₖ D := by
    simp only [T,← kroneckerMap_transpose,← mul_kronecker_mul,sqrt_kron (hg X).2 (hg Y).2,B,D]
  let R := A ⊗ₖ C + B ⊗ₖ D
  have hR : 0 ≤ R := add_nonneg (kron_nonneg (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _))
    (kron_nonneg (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _))
  have hp : T + Tᵀ ≤ R := by
    have h := absolute T
    rwa [hT₁,hT₂] at h
  have hn : -(T + Tᵀ) ≤ R := by
    have h := absolute (-T)
    simpa only [transpose_neg,neg_mul_neg,neg_add,hT₁,hT₂] using h
  have hscaled : t • (T + Tᵀ) ≤ R := by
    rcases abs_le.mp ht with ⟨hl,hu⟩
    by_cases hh : 0 ≤ t
    · exact scale_le hR hp hh hu
    · have hneg : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge hh)
      have hupper : -t ≤ 1 := by linarith only [hl]
      simpa only [neg_smul_neg] using scale_le hR hn hneg hupper
  refine hscaled.trans ?_
  have he : (4:ℝ) • (cap X ⊗ₖ cap Y) = (A+B) ⊗ₖ (C+D) := by
    change (4:ℝ) • (((1/2:ℝ) • (A+B)) ⊗ₖ ((1/2:ℝ) • (C+D))) = _
    simp only [smul_kronecker,kronecker_smul,smul_smul]
    norm_num
  rw [he,add_kronecker,kronecker_add,kronecker_add]
  apply Matrix.le_iff.mpr
  change ((A ⊗ₖ C + A ⊗ₖ D) + (B ⊗ₖ C + B ⊗ₖ D) - (A ⊗ₖ C + B ⊗ₖ D)).PosSemidef
  rw [show ((A ⊗ₖ C + A ⊗ₖ D) + (B ⊗ₖ C + B ⊗ₖ D) - (A ⊗ₖ C + B ⊗ₖ D)) =
    A ⊗ₖ D + B ⊗ₖ C by abel]
  exact (kron_nonneg (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _)).posSemidef.add
    (kron_nonneg (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _)).posSemidef

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends
end
