module

public import ONModel3D.Definition
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Alignment in the two-coordinate plane in continuity/sphere.md (2).
The reflection sending the original mean to its planar representative
fixes the constrained coordinate whenever the two values agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

theorem abs_coord_le_sqrt (hij : i ≠ j) (m : SpinSpace N) :
    |m i| ≤ Real.sqrt (‖m‖^2 - (m j)^2) := by
  apply Real.abs_le_sqrt
  rw [le_sub_iff_add_le,EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_sum_compl ({i,j} : Finset (Fin N)) (fun k => ‖m k‖^2),
    Finset.sum_pair hij]
  simp only [Real.norm_eq_abs,sq_abs]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem exists_planar (hij : i ≠ j) (m : SpinSpace N) {b : ℝ} (hb : b^2 ≤ ‖m‖^2) :
    ∃ w : SpinSpace N, ‖m‖ = ‖w‖ ∧ w j = b ∧ w i = Real.sqrt (‖m‖^2 - b^2) := by
  let a := Real.sqrt (‖m‖^2 - b^2)
  refine ⟨EuclideanSpace.single i a + EuclideanSpace.single j b, ?_, ?_, ?_⟩
  · have ha : a^2 = ‖m‖^2 - b^2 := Real.sq_sqrt (sub_nonneg.mpr hb)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_add_sq_real,
      EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,hij,ha]
  · simp [EuclideanSpace.single,hij.symm]
  · simp [EuclideanSpace.single,hij,a]

theorem exists_align_fixed (hij : i ≠ j) (m : SpinSpace N) :
    ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, (∀ x, U x j = x j) ∧
      U m i = Real.sqrt (‖m‖^2 - (m j)^2) := by
  have hj : (m j)^2 ≤ ‖m‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le m j) 2
  obtain ⟨w,hw,hb,ha⟩ := exists_planar hij m hj
  let U := (ℝ ∙ (m-w))ᗮ.reflection
  have hU : U (EuclideanSpace.single j 1) = EuclideanSpace.single j 1 := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right]
    simp [EuclideanSpace.inner_single_left,hb]
  refine ⟨U,fun x => ?_,?_⟩
  · have he := U.inner_map_map (EuclideanSpace.single j 1) x
    rw [hU] at he
    simpa [EuclideanSpace.inner_single_left] using he
  · rw [show U m = w from Submodule.reflection_sub hw,ha]

theorem exists_align (hij : i ≠ j) (m : SpinSpace N) {b : ℝ} (hb : 0 ≤ b) (hbm : b ≤ ‖m‖) :
    ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, U m j = b ∧
      U m i = Real.sqrt (‖m‖^2 - b^2) := by
  obtain ⟨w,hw,hj,hi⟩ := exists_planar hij m (pow_le_pow_left₀ hb hbm 2)
  refine ⟨(ℝ ∙ (m-w))ᗮ.reflection,?_⟩
  rw [Submodule.reflection_sub hw]
  exact ⟨hj,hi⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
