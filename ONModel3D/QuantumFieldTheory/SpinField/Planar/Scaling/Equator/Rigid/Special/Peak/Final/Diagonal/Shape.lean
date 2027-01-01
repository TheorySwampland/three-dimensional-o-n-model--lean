module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Retain an arbitrarily small inverse power of the
hole to make the diagonal majorant integrable. The loss in the
large comparison region is polynomial in the region radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r v ε H A E J K h : ℝ}

theorem shape_small (hu : 0 < u) (ht : τ ∈ Ioc (0:ℝ) 1) (hy : y ≠ 0)
    (h : ‖y‖ ≤ 1) (δ : ℝ) :
    Single.shape u y ≤ (u^(-τ)+1)*weight τ δ y := by
  have hp := norm_pos_iff.mpr hy
  have h₀ : (‖y‖+u)^(-(3:ℝ)) ≤ u^(-τ)*‖y‖^(-(3-τ)) := by
    rw [show -(3:ℝ) = -τ + -(3-τ) by ring,rpow_add (by positivity : 0 < ‖y‖+u)]
    exact mul_le_mul
      (rpow_le_rpow_of_nonpos hu (le_add_of_nonneg_left hp.le) (neg_nonpos.mpr ht.1.le))
      (rpow_le_rpow_of_nonpos hp (le_add_of_nonneg_right hu.le) (by linarith only [ht.2]))
      (by positivity) (by positivity)
  have h₁ : ‖y‖^(-(2:ℝ)) ≤ ‖y‖^(-(3-τ)) :=
    rpow_le_rpow_of_exponent_ge hp h (by linarith only [ht.2])
  exact ((add_le_add h₀ h₁).trans_eq (by rw [← add_one_mul])).trans
    (mul_le_mul_of_nonneg_left (inside h) (by positivity))

theorem shape_large (hu : 0 < u) (h : 1 ≤ ‖y‖) : Single.shape u y ≤ 2 := by
  unfold Single.shape
  conv_rhs => rw [show (2:ℝ) = 1+1 by norm_num]
  exact add_le_add (rpow_le_one_of_one_le_of_nonpos
    (h.trans (le_add_of_nonneg_right hu.le)) (by norm_num))
    (rpow_le_one_of_one_le_of_nonpos h (by norm_num))

theorem shape (hu : 0 < u) (ht : τ ∈ Ioc (0:ℝ) 1) (hd : δ ≤ 1)
    (hy : y ≠ 0) (he : 1 ≤ E) (hr : ‖y‖ ≤ E) :
    Single.shape u y ≤ (u^(-τ)+1+2*(2*E)^4)*weight τ δ y := by
  have hp := positive τ δ y
  rw [add_mul (u^(-τ)+1)]
  rcases le_total ‖y‖ 1 with h|h
  · exact (shape_small hu ht hy h δ).trans (le_add_of_nonneg_right (by positivity))
  have ho := outside (τ := τ) hd hr he
  rw [mul_assoc (2:ℝ)]
  exact (shape_large hu h).trans ((le_mul_of_one_le_right zero_le_two ho).trans
    (le_add_of_nonneg_left (by positivity)))

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
