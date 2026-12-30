module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Conjugate

/-! The genuine row representation preserves the unit and adjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open Light.Edge (regionHom_apply)
open scoped Matrix.Norms.L2Operator

attribute [local irreducible] restrict digit

variable (β : Band)

private theorem digit_matrix_limit (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ)
    (T : Whole β →L[ℂ] Whole β)
    (hT : ∀ x : Whole β, Tendsto (fun p => ‖Light.Edge.Coarse.act s M p (restrict β p x) -
      restrict β p (T x)‖) (mesh atTop) (𝓝 0)) (x y : Whole β) :
    Tendsto (fun p : Index => ⟪restrict β p x, Light.Edge.Coarse.act s M p (restrict β p y)⟫_ℂ)
      (mesh atTop) (𝓝 ⟪x, T y⟫_ℂ) := by
  let e (p : Index) := Light.Edge.Coarse.act s M p (restrict β p y) - restrict β p (T y)
  have he : Tendsto (fun p => ⟪restrict β p x, e p⟫_ℂ) (mesh atTop) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (g := fun p => ‖x‖ * ‖e p‖) (fun _ => norm_nonneg _) (fun p => ?_) ?_
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (Coarse.restrict_le p x) (norm_nonneg _))
    · simpa only [mul_zero] using (hT y).const_mul ‖x‖
  have hreturn : Tendsto (fun p : Index => ⟪restrict β p x, restrict β p (T y)⟫_ℂ)
      (mesh atTop) (𝓝 ⟪x, T y⟫_ℂ) := by
    refine ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (return_limit β atTop (T y))).congr fun p => ?_
    exact ContinuousLinearMap.adjoint_inner_right (restrict β p) _ _
  have hadd := he.add hreturn
  rw [zero_add] at hadd
  refine hadd.congr fun p => ?_
  rw [← inner_add_right]
  dsimp only [e]
  rw [sub_add_cancel]

/-- The strong approximation along the meshes determines the whole-plane operator. -/
theorem digit_unique (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ)
    (T : Whole β →L[ℂ] Whole β)
    (hT : ∀ (l : Filter ℕ) (x : Whole β), Tendsto (fun p => ‖Light.Edge.Coarse.act s M p (restrict β p x) -
      restrict β p (T x)‖) (mesh l) (𝓝 0)) :
    digit β s M = T := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  exact tendsto_nhds_unique
    (digit_matrix_limit β s M (digit β s M) (digit_strong β s M atTop) x y)
    (digit_matrix_limit β s M T (hT atTop) x y)

theorem digit_one (s : Finset Bit) : digit β s 1 = 1 := by
  refine digit_unique β s 1 1 fun l x => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Coarse.eventually_total β l s] with p hp
  have h : Light.Edge.Coarse.act s 1 p = 1 := by
    rw [Light.Edge.Coarse.act_of_subset _ hp, ← regionHom_apply, map_one]
  simp only [h, one_apply_eq_self, sub_self, norm_zero]

set_option maxHeartbeats 950000 in
theorem digit_star (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ) :
    digit β s (star M) = star (digit β s M) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  refine tendsto_nhds_unique
    (digit_matrix_limit β s (star M) (digit β s (star M)) (digit_strong β s (star M) atTop) x y) ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (digit β s M x) y]
  refine ((digit_matrix_limit β s M (digit β s M) (digit_strong β s M atTop) y x).star).congr' ?_
  filter_upwards [Coarse.eventually_total β atTop s] with p hp
  rw [Light.Edge.Coarse.act_of_subset M hp, Light.Edge.Coarse.act_of_subset (star M) hp, ← Recover.star_onRegion,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact inner_conj_symm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge
end
