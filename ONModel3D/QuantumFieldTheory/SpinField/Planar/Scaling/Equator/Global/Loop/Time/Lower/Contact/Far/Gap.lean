module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Far.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Purify
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Complex

/-! A contraction on the unmeasured coordinates realizes the far exchange up to the information error. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far

open Matrix UniqueCFT.Entropy
open Light.Lift (expect real_trace)
open scoped Matrix.Norms.L2Operator Kronecker

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem swap_gap (A : Matrix K (I × J) ℂ) (ρ : Matrix (I × J) (I × J) ℝ)
    (hA : Aᴴ*A = ρ.map Complex.ofReal) (hρ : ρ.PosSemidef) (hr : ρ.trace = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hinfo : Mutual.info ρ ≤ ε^2/27) :
    ∃ W : Matrix (K × K) (K × K) ℂ, ‖W‖ ≤ 1 ∧
      ‖Light.Wave.embed (W*(A ⊗ₖ A) - (A ⊗ₖ A).submatrix id (exchange I J))‖^2 ≤ 4*ε := by
  let e := exchange I J
  let M := A ⊗ₖ A
  let F := M.submatrix id e
  let R := ρ ⊗ₖ ρ
  let D := R - reindex e e R
  have hM : Mᴴ*M = R.map Complex.ofReal := by
    change (A ⊗ₖ A)ᴴ*(A ⊗ₖ A) = _
    rw [conjTranspose_kronecker,← mul_kronecker_mul,hA]
    ext i j
    simp only [R,kroneckerMap_apply,Matrix.map_apply,Complex.ofReal_mul]
  have hF : Fᴴ*F = (reindex e e R).map Complex.ofReal := by
    have hf : Fᴴ*F = (Mᴴ*M).submatrix e e := by
      ext i j
      simp only [F,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
    rw [hf,hM]
    ext i j
    simp only [e,Matrix.submatrix_apply,Matrix.map_apply,Matrix.reindex_apply,exchange_symm]
  have hD : Mᴴ*M-Fᴴ*F = D.map Complex.ofReal := by
    rw [hM,hF]
    ext i j
    simp only [D,Matrix.map_apply,Matrix.sub_apply,Complex.ofReal_sub]
  obtain ⟨W,Z,hW,hZ,hgap⟩ := Light.Recover.purify M F
  rw [hD] at hgap
  change ‖Light.Wave.embed (W*M-F)‖^2 + ‖Light.Wave.embed (Wᴴ*F-M)‖^2 ≤ (expect D Z).re at hgap
  rw [real_trace] at hgap
  have ht := exchange_density ρ hρ hr hε hinfo (Z.map Complex.re) ((Decay.norm_real_part Z).trans hZ)
  exact ⟨W,hW,(le_add_of_nonneg_right (sq_nonneg _)).trans
    (hgap.trans ((le_abs_self _).trans ht))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far
end
