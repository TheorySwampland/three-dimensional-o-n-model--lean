module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Kernel.Bond
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Positivity of the finite angular transfer operator -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Kernel

open Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator

variable {σ B : Type*} [Fintype B] [Fintype σ]

/-- The half-layer factors preserve positivity by diagonal conjugation. -/
theorem transfer_posSemidef {β : ℝ} (hβ : 0 ≤ β) (S : σ → Spin 2) (a b : B → B) :
    (transfer β S a b).PosSemidef := by
  let D := diagonal (half β S a b)
  let c : ℝ := (Fintype.card (B → σ) : ℝ)⁻¹
  have h := (vertical_posSemidef hβ S (B := B)).conjTranspose_mul_mul_same D
  have hD : Dᴴ = D := by simp [D]
  rw [hD] at h
  convert h.smul (a := c) (inv_nonneg.mpr (Nat.cast_nonneg _)) using 1
  ext x y
  change transfer β S a b x y = c * (D * vertical β S * D : Matrix (B → σ) (B → σ) ℝ) x y
  simp only [transfer, D, c, mul_diagonal, diagonal_mul]

private theorem ofReal_posSemidef {I : Type*} [Fintype I] {A : Matrix I I ℝ}
    (hA : A.PosSemidef) : (A.map Complex.ofReal).PosSemidef := by
  obtain ⟨Q, hQ⟩ := real_gram_factor hA
  have hstar : Qᴴ.map Complex.ofRealHom = (Q.map Complex.ofRealHom)ᴴ := by
    ext i j
    simp [conjTranspose_apply]
  change (A.map Complex.ofRealHom).PosSemidef
  rw [hQ, Matrix.map_mul, hstar]
  exact posSemidef_conjTranspose_mul_self _

/-- The transfer matrix, with entries embedded in the complex numbers. -/
noncomputable def complexTransfer (β : ℝ) (S : σ → Spin 2) (a b : B → B) :
    Matrix (B → σ) (B → σ) ℂ :=
  (transfer β S a b).map Complex.ofReal

theorem complexTransfer_posSemidef {β : ℝ} (hβ : 0 ≤ β) (S : σ → Spin 2) (a b : B → B) :
    (complexTransfer β S a b).PosSemidef :=
  ofReal_posSemidef (transfer_posSemidef hβ S a b)

theorem complexTransfer_isHermitian {β : ℝ} (hβ : 0 ≤ β) (S : σ → Spin 2) (a b : B → B) :
    (complexTransfer β S a b).IsHermitian :=
  (complexTransfer_posSemidef hβ S a b).isHermitian

theorem complexTransfer_isPositive {β : ℝ} (hβ : 0 ≤ β) (S : σ → Spin 2) (a b : B → B) :
    (toEuclideanCLM (n := B → σ) (𝕜 := ℂ) (complexTransfer β S a b)).IsPositive := by
  rw [← ContinuousLinearMap.isPositive_toLinearMap_iff, coe_toEuclideanCLM_eq_toEuclideanLin,
    isPositive_toEuclideanLin_iff]
  exact complexTransfer_posSemidef hβ S a b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Kernel
end
