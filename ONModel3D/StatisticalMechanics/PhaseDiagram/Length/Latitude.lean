module

public import ONModel3D.Definition
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! The stabilizer of an axis acts transitively on each latitude,
as used for the zonal averages in continuity/sphere.md, line 80.
The reflection argument of Length.Align includes the two poles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open scoped InnerProductSpace

variable {N : ℕ+} {i j k : Fin N}

def pole (i : Fin N) : SpinSpace N := EuclideanSpace.single i 1

def latitude (i j : Fin N) (t : ℝ) : SpinSpace N :=
  t • pole i + Real.sqrt (1 - t^2) • pole j

theorem pole_apply (i j : Fin N) : pole i j = if j = i then 1 else 0 := by
  simp [pole,EuclideanSpace.single]

theorem norm_pole (i : Fin N) : ‖pole i‖ = 1 := by
  simp [pole,EuclideanSpace.single,PiLp.norm_single]

theorem inner_pole (i : Fin N) (x : SpinSpace N) : ⟪pole i,x⟫_ℝ = x i := by
  simp [pole,EuclideanSpace.inner_single_left]

theorem latitude_apply_left (hij : i ≠ j) (t : ℝ) : latitude i j t i = t := by
  simp [latitude,pole_apply,hij]

theorem latitude_apply_right (hij : i ≠ j) (t : ℝ) :
    latitude i j t j = Real.sqrt (1 - t^2) := by
  simp [latitude,pole_apply,hij.symm]

theorem norm_latitude (hij : i ≠ j) {t : ℝ} (ht : |t| ≤ 1) :
    ‖latitude i j t‖ = 1 := by
  have ht' : 0 ≤ 1 - t^2 := sub_nonneg.mpr (by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg t) ht 2)
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,latitude,norm_add_sq_real,
    real_inner_smul_left,real_inner_smul_right,inner_pole,pole_apply,ite_eq_right hij]
  simp only [norm_smul,norm_pole,mul_one,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht',
    mul_zero,add_zero,add_sub_cancel,one_pow]

theorem exists_fix_of_norm_eq (i : Fin N) {x y : SpinSpace N} (hn : ‖x‖ = ‖y‖)
    (hi : x i = y i) :
    ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, U (pole i) = pole i ∧ U x = y := by
  refine ⟨(ℝ ∙ (x-y))ᗮ.reflection,?_,Submodule.reflection_sub hn⟩
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,
    inner_pole,inner_pole,hi,sub_self]

theorem exists_fix_latitude (hij : i ≠ j) (s : Spin N) :
    ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, U (pole i) = pole i ∧
      U (latitude i j (s.val i)) = s.val := by
  have ht : |s.val i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le s.val i).trans_eq (norm_eq_of_mem_sphere s)
  exact exists_fix_of_norm_eq i ((norm_latitude hij ht).trans (norm_eq_of_mem_sphere s).symm)
    (latitude_apply_left hij _)

theorem exists_fix_pole (hji : j ≠ i) (hki : k ≠ i) :
    ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, U (pole i) = pole i ∧ U (pole j) = pole k :=
  exists_fix_of_norm_eq i ((norm_pole j).trans (norm_pole k).symm)
    (by simp [pole_apply,hji.symm,hki.symm])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
