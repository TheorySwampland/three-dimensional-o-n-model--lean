module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Latitude
public import ONModel3D.StatisticalMechanics.PhaseDiagram.SignSpin
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Coordinate
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Relabel an orthonormal pair by two coordinate axes, transporting
the mirror in the second direction along the same isometry. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open scoped InnerProductSpace
open QuantumFieldTheory.SpinField.Critical.Amplitude (axis)

variable {N : ℕ+} {i j : Fin N}

theorem exists_align_plane (hij : i ≠ j) (v u : Spin N) (hu : ⟪v.val, u.val⟫_ℝ = 0) :
    ∃ V : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, V v.val = pole i ∧ V u.val = pole j := by
  let W := (ℝ ∙ (v.val - pole i))ᗮ.reflection
  have hv : W v.val = pole i :=
    Submodule.reflection_sub ((norm_eq_of_mem_sphere v).trans (norm_pole i).symm)
  have hn : ‖W u.val‖ = ‖pole j‖ := by
    rw [W.norm_map, norm_eq_of_mem_sphere, norm_pole]
  have hi : W u.val i = pole j i := by
    rw [← inner_pole, ← hv, W.inner_map_map, hu, pole_apply, ite_eq_right hij]
  obtain ⟨U, hU, hw⟩ := exists_fix_of_norm_eq i hn hi
  exact ⟨W.trans U, (congrArg U hv).trans hU, hw⟩

theorem mirror_transport {u : Spin N} {V : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N}
    (hV : V u.val = pole j) (s : Spin N) :
    rotateSpin (Sign.mirror (axis j)) (rotateSpin V s) =
      rotateSpin V (rotateSpin (Sign.mirror u) s) := by
  apply Subtype.ext
  change Sign.mirror (axis j) (rotateSpin V s).val = V (Sign.mirror u s.val)
  rw [Sign.mirror_apply, Sign.mirror_apply, map_sub, map_smul]
  change V s.val - (2 * ⟪pole j, V s.val⟫_ℝ) • pole j =
    V s.val - (2 * ⟪u.val, s.val⟫_ℝ) • V u.val
  rw [← hV, V.inner_map_map]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
