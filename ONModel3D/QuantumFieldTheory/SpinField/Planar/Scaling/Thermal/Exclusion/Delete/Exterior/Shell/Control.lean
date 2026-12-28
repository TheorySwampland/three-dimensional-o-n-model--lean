module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Mask
public import Mathlib.Tactic.Ring

/-! Two fixed radial functions suffice. The cost of rescaling the
small cutoff is exactly the inverse of the nearest distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell

open Packing (radius radius_le radius_pos Admits gap_le_one)
open Filter
open scoped Classical Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Finset E} {x y z : E}
variable {A : ℝ}

structure Control (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  base : ∀ y z : E, |base y - base z| ≤ A * dist y z
  outer : ∀ y z : E, |outer E y - outer E z| ≤ A * dist y z

theorem control (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ A, Control E A := by
  obtain ⟨A,hA⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (inner E).hasCompactSupport
    ((inner E).contDiff (n := 1)) one_ne_zero
  obtain ⟨B,hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (outer E).hasCompactSupport
    ((outer E).contDiff (n := 1)) one_ne_zero
  refine ⟨max (A:ℝ) B,(show 0 ≤ (A:ℝ) from A.coe_nonneg).trans
    (le_max_left ..),fun y z => ?_,fun y z => ?_⟩
  · rw [base,base,show 1 - inner E y - (1 - inner E z) =
      -(inner E y - inner E z) by ring,abs_neg,← Real.dist_eq]
    exact (hA.dist_le_mul y z).trans (mul_le_mul_of_nonneg_right
      (le_max_left ..) dist_nonneg)
  rw [← Real.dist_eq]
  exact (hB.dist_le_mul y z).trans (mul_le_mul_of_nonneg_right
    (le_max_right ..) dist_nonneg)

theorem Control.mask (h : Control E A) (S : Finset E) (x y z : E) :
    |mask S x y - mask S x z| ≤ A * (dist y z / radius S x) := by
  have he := h.outer ((radius S x)⁻¹ • (y-x)) ((radius S x)⁻¹ • (z-x))
  rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (radius_pos S x).le),inv_mul_eq_div,
    ← dist_eq_norm] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell
