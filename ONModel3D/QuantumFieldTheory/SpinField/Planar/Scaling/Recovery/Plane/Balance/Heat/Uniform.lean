module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Price.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One exponent controls every tilted reflection expansion throughout the spectral box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat

open Matrix

open Optimize (D E F G twice copies box positive tilt price price_pos tilt_nonneg tilt_trace)
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
open Real

private theorem twice_norm {I : Type} [Fintype I] [DecidableEq I] {X : Matrix I I ℝ} {u : ℝ}
    (hx : ‖X‖ ≤ exp u) : ‖twice X‖ ≤ exp (2*u) := by
  rw [two_mul,exp_add]
  exact (kron_norm X X).trans (mul_le_mul hx hx (norm_nonneg _) (exp_pos _).le)

theorem half_norm {I : Type} [Fintype I] [DecidableEq I]
    {L : ℝ} {h : Matrix I I ℝ} (hh : h ∈ box I L) :
    ‖twice (twice (twice (CFC.sqrt h)))‖ ≤ exp (4*L) := by
  convert twice_norm (twice_norm (twice_norm (sqrt_norm hh))) using 2
  ring

theorem uniform_faces {ε C M : ℝ} (hε : 0 < ε) (hM : 0 < M) (hC : 8*M ≤ C) :
    ∃ s > (0:ℝ), ∀ {I : Type} [Fintype I] [DecidableEq I] {r : ℝ} {P : Matrix (G I) (G I) ℝ},
      0 ≤ r → P.PosSemidef → P.trace = 1 → Faces P C r s ε →
      ∀ h ∈ box I (M*r), Four (tilt P h) (exp (2*ε*r)) := by
  obtain ⟨s,hs,h⟩ := exponent hε (show 0 ≤ C by linarith only [hM,hC])
  refine ⟨s,hs,?_⟩
  intro I _ _ r P hr hp ht hf b hb
  have hb' := positive hb
  have hv := (half_norm hb).trans (exp_le_exp.mpr (show 4*(M*r) ≤ C*r by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hM,hC]) hr))
  have hz := (inv_sqrt_price hb hp ht).trans (exp_le_exp.mpr (show 8*(M*r) ≤ C*r by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC hr))
  apply four_of_faces
  intro j
  exact h hr (price_pos hp ht hb') (hf j) hv hz (face_tilt j b P)
    (permute_nonneg _ (tilt_nonneg hp hb')) ((trace_permute _ _).trans (tilt_trace hp ht hb'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat
end
