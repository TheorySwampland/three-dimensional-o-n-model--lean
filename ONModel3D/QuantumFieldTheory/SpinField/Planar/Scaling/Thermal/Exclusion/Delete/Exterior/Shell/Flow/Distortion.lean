module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Uniform
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-! Control distances globally by integrating the first derivative
estimate. The chart is a homeomorphism of the entire space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff

variable {x y w : Point 2} {s t ρ : ℝ} {j : Fin 3}
open scoped NNReal

theorem Small.smooth (h : Small s) : ContDiff ℝ ∞ (total s) := by
  have hp : ContDiff ℝ ∞ (parameter s) :=
    (contDiff_const.mul base_smooth).mul cap.contDiff
  exact contDiff_iff_contDiffAt.mpr fun x => Flow.smooth hp
    (lt_trans (by norm_num : (0:ℝ)<1/2) (h x).1)

theorem Small.error (h : Small s) (x y : Point 2) :
    ‖total s x - total s y - (x - y)‖ ≤ 1/8 * ‖x - y‖ := by
  exact (convex_univ (𝕜 := ℝ) (E := Point 2)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => h.smooth.differentiable (by simp) z) (fun z _ => (h z).2.2)
    (Set.mem_univ y) (Set.mem_univ x)

theorem Small.distortion (h : Small s) (x y : Point 2) :
    7/8 * dist x y ≤ dist (total s x) (total s y) ∧
      dist (total s x) (total s y) ≤ 9/8 * dist x y := by
  have ht := abs_le.mp ((abs_norm_sub_norm_le _ _).trans (h.error x y))
  rw [dist_eq_norm,dist_eq_norm]
  constructor <;> linarith

theorem Small.homeo (h : Small s) :
    ∃ F : Point 2 ≃ₜ Point 2, ⇑F = total s := by
  let c : ℝ≥0 := ⟨1/8,by norm_num⟩
  let e := ContinuousLinearEquiv.refl ℝ (Point 2)
  have he : ApproximatesLinearOn (total s) (e : Point 2 →L[ℝ] Point 2) Set.univ c :=
    fun x _ y _ => h.error x y
  have hc : c < ‖(e.symm : Point 2 →L[ℝ] Point 2)‖₊⁻¹ := by
    change c < ‖ContinuousLinearMap.id ℝ (Point 2)‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id,inv_one,← NNReal.coe_lt_coe]
    change (1:ℝ)/8 < 1
    norm_num
  exact ⟨he.toHomeomorph _ (.inr hc),rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
