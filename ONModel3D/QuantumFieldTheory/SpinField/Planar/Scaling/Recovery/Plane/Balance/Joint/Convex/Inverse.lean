module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-! Inversion is operator convex on real positive definite matrices.
The convexity difference is a sum of two positive congruences. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open scoped MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem posDef_convex : Convex ℝ {h : Matrix I I ℝ | h.PosDef} := by
  intro X hx Y hy a b ha hb hab
  change X.PosDef at hx
  change Y.PosDef at hy
  change (a • X + b • Y).PosDef
  rcases ha.eq_or_lt with he | ha'
  · rw [← he,zero_add] at hab
    simpa only [← he,hab,zero_smul,zero_add,one_smul] using hy
  · exact (hx.smul ha').add_posSemidef (hy.posSemidef.smul hb)

private theorem inverse_square {X Z : Matrix I I ℝ} (hx : X.PosDef) (hz : Z.PosDef) :
    (X⁻¹ - Z⁻¹)ᴴ * X * (X⁻¹ - Z⁻¹) =
      X⁻¹ - Z⁻¹ - Z⁻¹ + Z⁻¹ * X * Z⁻¹ := by
  have hd := (isUnit_iff_isUnit_det X).mp hx.isUnit
  rw [conjTranspose_sub,hx.inv.isHermitian.eq,hz.inv.isHermitian.eq]
  calc
    _ = (X⁻¹ * X) * X⁻¹ - (X⁻¹ * X) * Z⁻¹ -
        Z⁻¹ * (X * X⁻¹) + Z⁻¹ * X * Z⁻¹ := by noncomm_ring
    _ = _ := by simp only [nonsing_inv_mul _ hd,mul_nonsing_inv _ hd,Matrix.one_mul,Matrix.mul_one]

theorem convex_inverse : ConvexOn ℝ {h : Matrix I I ℝ | h.PosDef} (fun h => h⁻¹) := by
  refine ⟨posDef_convex,?_⟩
  intro X hx Y hy a b ha hb hab
  change X.PosDef at hx
  change Y.PosDef at hy
  let Z := a • X + b • Y
  let V := Z⁻¹
  have hz : Z.PosDef := posDef_convex hx hy ha hb hab
  have hdet := (isUnit_iff_isUnit_det Z).mp hz.isUnit
  have hmix : a • (V*X*V) + b • (V*Y*V) = V := by
    calc
      _ = V*Z*V := by simp only [Z,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
      _ = _ := by rw [show V*Z = 1 from nonsing_inv_mul _ hdet,Matrix.one_mul]
  have hunit : a • V + b • V = V := by rw [← add_smul,hab,one_smul]
  have hsum :
      a • ((X⁻¹ - V)ᴴ * X * (X⁻¹ - V)) +
        b • ((Y⁻¹ - V)ᴴ * Y * (Y⁻¹ - V)) = a • X⁻¹ + b • Y⁻¹ - V := by
    rw [show V = Z⁻¹ from rfl,inverse_square hx hz,inverse_square hy hz]
    change a • (X⁻¹ - V - V + V*X*V) + b • (Y⁻¹ - V - V + V*Y*V) = _
    calc
      _ = a • X⁻¹ + b • Y⁻¹ - (a • V + b • V) - (a • V + b • V) +
          (a • (V*X*V) + b • (V*Y*V)) := by
        simp only [smul_add,smul_sub]
        abel
      _ = _ := by rw [hunit,hmix,sub_add_cancel]
  apply Matrix.le_iff.mpr
  change (a • X⁻¹ + b • Y⁻¹ - V).PosSemidef
  rw [← hsum]
  exact ((hx.posSemidef.conjTranspose_mul_mul_same _).smul ha).add
    ((hy.posSemidef.conjTranspose_mul_mul_same _).smul hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
