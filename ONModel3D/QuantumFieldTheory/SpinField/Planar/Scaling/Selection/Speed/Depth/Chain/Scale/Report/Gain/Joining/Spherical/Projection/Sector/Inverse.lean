module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Sector.Section
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-! An invariant orthogonal low sector inherits the same inverse
bound as the whole retained band. The inverse on this sector is
computed by finite-dimensional injectivity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

namespace Section

variable {U H : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

def Retained (b : Section U H) (L : U ≃L[ℝ] U) :=
  ∀ y, b.push (b.pull (L (b.push y))) = L (b.push y)

theorem restrict [FiniteDimensional ℝ H] {b : Section U H} {L : U ≃L[ℝ] U}
    (h : b.Retained L) (hb : ‖b.push‖ ≤ 1) (hd : ‖b.pull‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hl : ∀ x, ‖L.symm (b.push x)‖ ≤ B * ‖b.push x‖) :
    ∃ R : H ≃L[ℝ] H, (∀ x, b.push (R x) = L (b.push x)) ∧ ‖R.symm.toContinuousLinearMap‖ ≤ B := by
  let T := b.part L.toContinuousLinearMap
  have ht (x : H) : b.push (T x) = L (b.push x) := h x
  have hi : Function.Injective T.toLinearMap := by
    intro x y he
    change T x = T y at he
    have hu := L.injective ((ht x).symm.trans ((congrArg b.push he).trans (ht y)))
    exact (b.identity x).symm.trans ((congrArg b.pull hu).trans (b.identity y))
  let R := (LinearEquiv.ofBijective T.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  refine ⟨R,ht,ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_⟩
  have he : L.symm (b.push x) = b.push (R.symm x) := by
    apply L.injective
    rw [L.apply_symm_apply,← ht]
    exact congrArg b.push (R.apply_symm_apply x).symm
  have hk := hl x
  rw [he] at hk
  have hu := (b.pull.le_opNorm (b.push (R.symm x))).trans (mul_le_of_le_one_left (norm_nonneg _) hd)
  rw [b.identity] at hu
  exact hu.trans
    (hk.trans (mul_le_mul_of_nonneg_left ((b.push.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hb)) hB))

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (M : Submodule ℝ G) [M.HasOrthogonalProjection]

def orthogonal : Section G M :=
  ⟨M.subtypeL,M.orthogonalProjectionOnto,fun y => by simp⟩

theorem orthogonal_norm : ‖(orthogonal M).push‖ ≤ 1 ∧ ‖(orthogonal M).pull‖ ≤ 1 :=
  ⟨M.norm_subtypeL_le,M.orthogonalProjectionOnto.opNorm_le_bound zero_le_one
    fun x => by rw [one_mul]; exact M.norm_orthogonalProjectionOnto_apply_le x⟩

theorem retained {L : G ≃L[ℝ] G} (h : ∀ x ∈ M, L x ∈ M) :
    (orthogonal M).Retained L := by
  intro x
  exact M.starProjection_eq_self_iff.mpr (h x x.property)

end Section

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
