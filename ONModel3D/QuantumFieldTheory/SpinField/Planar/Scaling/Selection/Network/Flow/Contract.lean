module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Template
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The remainder on radial states contracts even after amplification by the cube of the ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical
open Stress.Insertion.Radial (UnitRadius flow_symm)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (low step one_step column_bound dual_bound invert)
open ContinuousLinearMap (adjoint)
open scoped Ring InnerProductSpace

namespace Coordinate

variable {Q : FieldLaw 2} {Δ B : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ 44)] (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    {f y : low Q Δ 44 →L[ℝ] space Q Δ}

private theorem small_remainder (hB : 2 ≤ B) :
    B^3 * (((B^44)⁻¹ + (B⁻¹)^44)*9) ≤ 1/2 := by
  have hB₀ : 0 < B := by linarith only [hB]
  have h₁ : 36 ≤ B^41 :=
    (show (36:ℝ) ≤ 2^41 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hB 41)
  rw [inv_pow]
  calc
    _ = 18 * B^3 / B^44 := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity),show B^44 = B^41 * B^3 from pow_add B 41 3]
      linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ B^3)]

theorem control (s : Letter.Packet.Field.Radial.System Q Δ) (hB : 2 ≤ B)
    (hf : ‖f - (low Q Δ 44).subtypeL‖ ≤ 1)
    (hy : ‖y - (low Q Δ 44).subtypeL‖ ≤ (B^44)⁻¹) (hg : ‖(adjoint y).comp f - 1‖ ≤ 1/4) :
    Control (radial (normalizedKernel Q) Δ B) (synth e f) (read e (adjoint y))
      (dual e f (adjoint y)) (B^3) := by
  have hB₁ : 1 ≤ B := by linarith only [hB]
  have hB₀ : 0 < B := one_pos.trans_le hB₁
  have ht : UnitRadius B⁻¹ := ⟨by positivity,inv_le_one_of_one_le₀ hB₁⟩
  have hm := hg.trans (show (1:ℝ)/4 ≤ 1/2 by norm_num)
  have hu := (invert hm).1
  refine ⟨flow_symm s.geometry.conformal s.geometry.bounded ht,left e _ _ hu,
    right e _ _ hu,?_⟩
  rw [remainder]
  obtain ⟨he,hg'⟩ := dual_bound hy (inv_le_one_of_one_le₀ (one_le_pow₀ hB₁))
  have h₁ := one_step s (show (0:ℝ) ≤ 44 by norm_num) ht (column_bound hf) hg' he hm
  rw [Real.rpow_ofNat] at h₁
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ B^3)).trans (small_remainder hB)

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
