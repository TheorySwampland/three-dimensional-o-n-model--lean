module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Digit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Region
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Conjugate

/-! # Identity and adjoints for the fixed-digit representation -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Light.Plane
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

attribute [local irreducible] Light.Plane.restrict

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

include hν in
private theorem digit_matrix_limit (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ)
    (T : Whole ν →L[ℂ] Whole ν)
    (hT : ∀ x : Whole ν, Tendsto (fun p => ‖Coarse.act s M p (restrict ν p x) -
      restrict ν p (T x)‖) (mesh atTop) (𝓝 0)) (x y : Whole ν) :
    Tendsto (fun p : Index => ⟪restrict ν p x, Coarse.act s M p (restrict ν p y)⟫_ℂ)
      (mesh atTop) (𝓝 ⟪x, T y⟫_ℂ) := by
  let e (p : Index) := Coarse.act s M p (restrict ν p y) - restrict ν p (T y)
  have he : Tendsto (fun p => ⟪restrict ν p x, e p⟫_ℂ) (mesh atTop) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (g := fun p => ‖x‖ * ‖e p‖) (fun _ => norm_nonneg _) (fun p => ?_) ?_
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (Coarse.restrict_le p x) (norm_nonneg _))
    · simpa only [mul_zero] using (hT y).const_mul ‖x‖
  have hreturn : Tendsto (fun p : Index => ⟪restrict ν p x, restrict ν p (T y)⟫_ℂ)
      (mesh atTop) (𝓝 ⟪x, T y⟫_ℂ) := by
    refine ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (return_limit hν atTop (T y))).congr fun p => ?_
    exact ContinuousLinearMap.adjoint_inner_right (restrict ν p) _ _
  have hadd := he.add hreturn
  rw [zero_add] at hadd
  refine hadd.congr fun p => ?_
  rw [← inner_add_right]
  dsimp only [e]
  rw [sub_add_cancel]

/-- The strong approximation along the meshes determines the whole-plane operator. -/
theorem digit_unique (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ)
    (T : Whole ν →L[ℂ] Whole ν)
    (hT : ∀ (l : Filter ℕ) (x : Whole ν), Tendsto (fun p => ‖Coarse.act s M p (restrict ν p x) -
      restrict ν p (T x)‖) (mesh l) (𝓝 0)) :
    digit hν s M = T := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  exact tendsto_nhds_unique
    (digit_matrix_limit hν s M (digit hν s M) (digit_strong hν s M atTop) x y)
    (digit_matrix_limit hν s M T (hT atTop) x y)

theorem digit_one (s : Finset Bit) : digit hν s 1 = 1 := by
  refine digit_unique hν s 1 1 fun l x => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Coarse.eventually_total hν l s] with p hp
  have h : Coarse.act s 1 p = 1 := by
    rw [Coarse.act_of_subset _ hp, ← regionHom_apply, map_one]
  simp only [h, one_apply_eq_self, sub_self, norm_zero]

set_option maxHeartbeats 950000 in
theorem digit_star (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ) :
    digit hν s (star M) = star (digit hν s M) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  refine tendsto_nhds_unique
    (digit_matrix_limit hν s (star M) (digit hν s (star M)) (digit_strong hν s (star M) atTop) x y) ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (digit hν s M x) y]
  refine ((digit_matrix_limit hν s M (digit hν s M) (digit_strong hν s M atTop) y x).star).congr' ?_
  filter_upwards [Coarse.eventually_total hν atTop s] with p hp
  rw [Coarse.act_of_subset M hp, Coarse.act_of_subset (star M) hp, ← Recover.star_onRegion,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact inner_conj_symm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
