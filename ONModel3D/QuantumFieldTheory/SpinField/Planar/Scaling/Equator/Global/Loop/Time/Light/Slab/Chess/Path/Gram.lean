module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Block
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

/-! # Gram boundaries of a weighted open transfer path -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] {K : Matrix I I ℝ}

/-- The real factor used at both boundaries of the column, embedded into complex matrices. -/
def gramFactor (hK : K.PosSemidef) : Matrix I I ℂ :=
  (Kernel.real_gram_factor hK).choose.map Complex.ofRealHom

theorem gramFactor_spec (hK : K.PosSemidef) :
    (gramFactor hK)ᴴ * gramFactor hK = K.map Complex.ofRealHom := by
  let G := (Kernel.real_gram_factor hK).choose
  have hG : Gᴴ.map Complex.ofRealHom = (G.map Complex.ofRealHom)ᴴ := by
    ext a b
    simp only [Matrix.map_apply, conjTranspose_apply, star_trivial, Complex.ofRealHom_eq_coe,
      Complex.star_def, Complex.conj_ofReal]
  change (G.map Complex.ofRealHom)ᴴ * G.map Complex.ofRealHom = _
  rw [← hG, ← Matrix.map_mul, ← (Kernel.real_gram_factor hK).choose_spec]

theorem gramFactor_norm_sq (hK : K.PosSemidef) :
    ‖gramFactor hK‖^2 = ‖K.map Complex.ofRealHom‖ := by
  rw [← gramFactor_spec hK, ← star_eq_conjTranspose, CStarRing.norm_star_mul_self, pow_two]

/-- The Gram-boundaried open path is the matrix of the same marked column. -/
theorem openPath_column (hK : K.PosSemidef) (h : ℕ) (f : (Fin (h+1) → I) → ℂ) :
    gramFactor hK * openPath (K.map Complex.ofRealHom) h f * (gramFactor hK)ᴴ =
      (column hK h).matrix f := by
  ext a b
  rw [openPath_mul_apply, Chain.matrix]
  refine Finset.sum_congr rfl fun x _ => ?_
  let G := (Kernel.real_gram_factor hK).choose
  simp only [gramFactor, Matrix.map_apply, conjTranspose_apply, Complex.ofRealHom_eq_coe,
    Complex.star_def, Complex.conj_ofReal]
  change (G a (x 0) : ℂ) * ((∏ d : Fin h, (K (x d.castSucc) (x d.succ) : ℂ)) * f x) *
    (G b (x (Fin.last h)) : ℂ) =
      (G a (x 0) : ℂ) * ((inside K x * G b (x (Fin.last h)) : ℝ) : ℂ) * f x
  rw [Complex.ofReal_mul, inside, Complex.ofReal_prod]
  ring

theorem openPath_bound (hK : K.PosSemidef) (h : ℕ) (f : (Fin (h+1) → I) → ℂ) :
    ‖K.map Complex.ofRealHom * openPath (K.map Complex.ofRealHom) h f * K.map Complex.ofRealHom‖ ≤
      ‖K.map Complex.ofRealHom‖ * ‖(column hK h).matrix f‖ := by
  let G := gramFactor hK
  let C := G * openPath (K.map Complex.ofRealHom) h f * Gᴴ
  calc
    _ = ‖Gᴴ * C * G‖ := by
      dsimp only [C, G]
      rw [← gramFactor_spec hK]
      simp only [mul_assoc]
    _ ≤ (‖Gᴴ‖ * ‖C‖) * ‖G‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = _ := by
      have hstar : ‖Gᴴ‖ = ‖G‖ := by rw [← star_eq_conjTranspose, norm_star]
      rw [hstar, ← gramFactor_norm_sq hK, pow_two]
      change (‖G‖ * ‖C‖) * ‖G‖ = (‖G‖ * ‖G‖) * ‖(column hK h).matrix f‖
      rw [show C = _ from openPath_column hK h f]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
