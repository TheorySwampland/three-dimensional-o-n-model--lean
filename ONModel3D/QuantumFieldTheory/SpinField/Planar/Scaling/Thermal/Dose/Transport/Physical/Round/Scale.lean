module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Turn
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! A net of the plane in another unit of length. Boards and disks keep their meaning. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open MeasureTheory
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {κ : ℝ}

/-- The net read in units of length κ. -/
@[expose] def rescale (κ : ℝ) (M : Set ℂ → VonNeumannAlgebra H) (C : Set ℂ) : VonNeumannAlgebra H := M (κ • C)

theorem rescale_disc (hκ : 0 < κ) (ρ : ℝ) : rescale κ M (disc ρ) = M (disc (κ * ρ)) := by
  rw [rescale, disc, disc, smul_ball hκ.ne', smul_zero, Real.norm_of_nonneg hκ.le]

private theorem back (hκ : 0 < κ) (C : Set ℂ) : rescale κ M (κ⁻¹ • C) = M C := by
  rw [rescale, smul_inv_smul₀ hκ.ne']

private def board (hκ : 0 < κ) {X Y : Set ℂ} (B : Board M D P X Y) :
    Board (rescale κ M) D P (κ⁻¹ • X) (κ⁻¹ • Y) where
  T := B.T
  E := B.E
  cone := B.cone
  cuts := B.cuts
  first := by rw [back hκ]; exact B.first
  second := by rw [back hκ]; exact B.second
  left := B.left
  right := B.right
  resets_left := B.resets_left
  resets_right := B.resets_right
  left_far := by rw [back hκ]; exact B.left_far
  right_far := by rw [back hκ]; exact B.right_far

theorem Round.scale (R : Round M D P) (hκ : 0 < κ) : Round (rescale κ M) D P where
  abelian := R.abelian
  mono ρ σ hρ hs := by
    rw [rescale_disc hκ, rescale_disc hκ]
    exact R.mono _ _ (mul_pos hκ hρ) (mul_le_mul_of_nonneg_left hs hκ.le)
  start := by
    obtain ⟨X, Y, ⟨B⟩⟩ := R.start
    exact ⟨_, _, ⟨board hκ B⟩⟩
  inner σ hσ N hN := by
    rw [rescale_disc hκ]
    refine R.inner _ (mul_pos hκ hσ) N fun ρ hρ h => ?_
    have h' := hN (κ⁻¹ * ρ) (mul_pos (inv_pos.mpr hκ) hρ) ((inv_mul_lt_iff₀ hκ).mpr h)
    rwa [rescale_disc hκ, mul_inv_cancel_left₀ hκ.ne'] at h'
  cover ρ σ hρ hs Q hQ := by
    rw [rescale_disc hκ]
    refine R.cover _ _ (mul_pos hκ hρ) (mul_lt_mul_of_pos_left hs hκ) Q fun X Y ⟨B⟩ hX => ?_
    have h := hQ _ _ ⟨board hκ B⟩ (by rwa [rescale_disc hκ, back hκ])
    rwa [back hκ] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
