module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Gibbs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Square
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Gibbs
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Expansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A local Gibbs projection preserves the reflected square of the
difference from another negative-time test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice

open MeasureTheory StatisticalMechanics PhaseDiagram
open Contact

local notation "Ω" => SpinConfiguration 2

theorem square_sub_project_eq (b : Length.Band) {T : Finset Site} {W G : Ω → ℝ}
    (hT : ∀ x ∈ neighborhood T, x 0 < 0) (hW : Continuous W)
    (hWs : DependsOn W (T : Set Site)) (hG : negative G) :
    square b (W-G) = square b (project b T W-G) := by
  obtain ⟨hc,A,hA,hd⟩ := hG
  have he := update_reflected_left b hT hA hW hc hd
  have h₁ := square_sub b hW hc
  have h₂ := square_sub b (project_continuous b T hW) hc
  erw [square_project_eq b hT hW hWs, he] at h₁
  exact sub_left_inj.mp (h₁.trans h₂.symm)

theorem square_split (b : Length.Band) {W V G : Ω → ℝ}
    (hW : negative W) (hV : negative V) (hG : negative G) :
    square b (W-G) ≤ 2 * square b (W-V) + 2 * square b (V-G) := by
  let U := W-V
  let Z := V-G
  have hU : negative U := hW.sub hV
  have hZ : negative Z := hV.sub hG
  have h := (hU.sub hZ).square_nonneg b
  have h₁ := square_sub b hU.1 hZ.1
  have h₂ := square_sub b hU.1 hZ.1.neg
  have he : U - -Z = W-G := by
    funext σ
    simp only [U,Z,Pi.sub_apply,Pi.neg_apply]
    ring
  have hn : square b (-Z) = square b Z := by simp only [square,Pi.neg_apply,neg_mul_neg]
  rw [he,hn] at h₂
  simp only [Pi.neg_apply,mul_neg,integral_neg] at h₂
  change square b (W-G) ≤ 2 * square b U + 2 * square b Z
  linarith only [h,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice
end
