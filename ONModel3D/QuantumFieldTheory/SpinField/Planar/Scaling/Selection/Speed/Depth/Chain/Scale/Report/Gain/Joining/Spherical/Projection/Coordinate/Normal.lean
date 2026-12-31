module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Center
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On the radial Hilbert space the centered projections of
either parity are contractions. Their inverses on invariant
subspaces incur no additional distortion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open scoped RealInnerProductSpace

namespace Signed.Data

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {a : Data G} {ε : ℝ}

structure Normal (a : Data G) : Prop where
  isometry : ∀ x, ‖a.spin x‖ = ‖x‖
  read : ∀ x, a.value x = ⟪x,a.unit⟫

theorem center_norm (h : a.Normal) (x : G) : ‖a.center x‖ ≤ ‖x‖ := by
  have hz : ⟪a.center x,a.unit⟫ = 0 := by rw [← h.read,a.centered]
  have he : a.center x + a.value x • a.unit = x := by rw [a.center_apply,sub_add_cancel]
  have hn := norm_add_sq_real (a.center x) (a.value x • a.unit)
  rw [he,real_inner_smul_right,hz] at hn
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith only [hn,sq_nonneg ‖a.value x • a.unit‖])

theorem sector_norm (h : a.Normal) (hε : ε^2 = 1) (x : G) :
    ‖a.sector ε x‖ ≤ ‖x‖ := by
  have he : |ε| = 1 := (sq_eq_sq₀ (abs_nonneg ε) zero_le_one).mp
    (by rw [sq_abs,hε,one_pow])
  rw [sector,ContinuousLinearMap.comp_apply,part_apply,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans ?_
  rw [norm_smul,Real.norm_eq_abs,he,h.isometry,one_mul]
  linarith only [center_norm h x]

theorem projection_norm (h : a.Normal) (hε : ε^2 = 1) :
    ‖(a.projection ε hε).push‖ ≤ 1 ∧ ‖(a.projection ε hε).pull‖ ≤ 1 := by
  refine ⟨(a.space ε).norm_subtypeL_le,ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_⟩
  exact fun x => (sector_norm h hε x).trans_eq (one_mul _).symm

end Signed.Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
