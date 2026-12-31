module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Sector.Inverse
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Transport orthogonality through a subspace in which the
spectral projection is invariant. This compares a retained
sector to the surrounding Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open scoped RealInnerProductSpace

namespace First

variable {H E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : E →ₗᵢ[ℝ] H) (M : Submodule ℝ H)

abbrev cut := M.comap j.toLinearMap

theorem orthogonal [M.HasOrthogonalProjection]
    (h : ∀ y, ∃ z, j z = M.starProjection (j y)) {x : E}
    (hx : x ∈ (cut j M)ᗮ) : j x ∈ Mᗮ := by
  obtain ⟨z,hz⟩ := h x
  have hm : j z ∈ M := hz.symm ▸ M.starProjection_apply_mem _
  have hv : ⟪j z,j x⟫ = 0 := by
    rw [j.inner_map_map]
    exact hx z hm
  have hu : j z = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      _ = ⟪M.starProjection (j z),j x⟫ := by
        rw [M.inner_starProjection_left_eq_right,← hz]
      _ = 0 := by rw [Submodule.starProjection_eq_self_iff.mpr hm,hv]
  have he := M.sub_starProjection_mem_orthogonal (j x)
  rwa [← hz,hu,sub_zero] at he

variable {T : H →L[ℝ] H} {L : E ≃L[ℝ] E} {n : ℕ}

theorem forward (hT : ∀ x ∈ M, T x ∈ M) {x : H} (hx : x ∈ M) (n : ℕ) :
    (T^n) x ∈ M := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact hT _ ih

theorem retained [FiniteDimensional ℝ E] (hT : ∀ x ∈ M, T x ∈ M)
    (h : ∀ x, j (L x) = (T^n) (j x)) :
    (Section.orthogonal (cut j M)).Retained L := by
  apply Section.retained
  intro x hx
  change j (L x) ∈ M
  rw [h]
  exact forward M hT hx _

end First

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
