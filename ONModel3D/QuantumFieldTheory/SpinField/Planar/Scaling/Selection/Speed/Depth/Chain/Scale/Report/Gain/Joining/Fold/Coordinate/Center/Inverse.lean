module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Linked

/-! Preserve the coefficient link under inversion of a series with constant coefficient one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open UniqueCFT.Report (Law)
open Marginal
open scoped Classical

variable {Ω I : Type} [Fintype Ω] {k : ℕ}
    {f W : Ω → Direction} {F V : ℝ → Ω → Direction}

theorem opposite (g : Direction) (h : constantCoeff g = 1) :
    Shield.tilt (-logOf g) = g⁻¹ := by
  have hp : g ≠ 0 := by
    intro he
    rw [he,map_zero] at h
    exact zero_ne_one h
  apply mul_right_cancel₀ hp
  have hz := constantCoeff_logOf h
  have ht : constantCoeff (-logOf g) = 0 := by rw [map_neg,hz,neg_zero]
  rw [PowerSeries.inv_mul_cancel _ (by rw [h]; exact one_ne_zero)]
  have h₁ := Shield.tilt_add ht hz
  rw [Grade.tilt_log h,neg_add_cancel] at h₁
  rw [← h₁]
  exact Shield.tilt_zero

theorem inverse {g : Direction} {G : ℝ → Direction}
    (h : Grade.linked k (g,G)) (hg : constantCoeff g = 1)
    (hG : ∀ t, constantCoeff (G t) = 1) :
    Grade.linked k (g⁻¹,fun t => (G t)⁻¹) := by
  have hl := h.log hg hG
  have ht : Grade.linked k (-logOf g,fun t => -logOf (G t)) := by
    simpa only [neg_one_smul] using! hl.smul (-1)
  have hz : constantCoeff (-logOf g) = 0 := by
    rw [map_neg,constantCoeff_logOf hg,neg_zero]
  have hz' (t : ℝ) : constantCoeff (-logOf (G t)) = 0 := by
    rw [map_neg,constantCoeff_logOf (hG t),neg_zero]
  have hi : Grade.linked k (Shield.tilt (-logOf g),fun t => Shield.tilt (-logOf (G t))) :=
    ht.tilt hz hz'
  simpa only [opposite _ hg,fun t => opposite _ (hG t)] using hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end
