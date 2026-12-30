module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Window
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Positivity

/-! Convolution in time and space produces a dense set of vectors smooth
under the joint translation group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Conserve

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open Equator.Rigid.Special.Radial (Shift Clock arrow)
open ContinuousLinearMap (lsmul)
open scoped Convolution
open scoped Topology InnerProductSpace ContDiff

theorem volume_haar : (volume : Measure (ℝ × ℂ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

attribute [local instance] volume_haar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : ℝ × ℂ → Motion H} {x y : H}

/-- Vectors with a smooth orbit under all real translations. -/
def Regular (R : ℝ × ℂ → Motion H) (x : H) : Prop :=
  ContDiff ℝ ∞ fun p => R p x

theorem Regular.translate (hR : Shift R) (hx : Regular R x) (p : ℝ × ℂ) :
    Regular R (R p x) := by
  have he : (fun q => R q (R p x)) = fun q => R (q+p) x :=
    funext fun q => (DFunLike.congr_fun (hR.add q p) x).symm
  rw [Regular,he]
  exact ContDiff.comp hx (contDiff_id.add contDiff_const)

theorem Regular.time (hx : Regular R x) : x ∈ Radial.orbit (Radial.time R) :=
  Radial.mem_orbit.mpr (ContDiff.comp hx (contDiff_id.prodMk contDiff_const))

theorem Regular.back (hx : Regular R x) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => R (-p) x) :=
  ContDiff.comp hx contDiff_neg

variable [CompleteSpace H]

private theorem smooth (hR : Shift R) (x : H) (b : ContDiffBump (0 : ℝ × ℂ)) :
    Regular R ((b.normed volume ⋆[lsmul ℝ ℝ,volume] (fun p => R p x)) 0) := by
  let f (p : ℝ × ℂ) := R p x
  have hc : Continuous f := hR.strong x
  have hi := hc.locallyIntegrable (μ := volume)
  have he : (fun p => R p ((b.normed volume ⋆[lsmul ℝ ℝ,volume] f) 0)) =
      b.normed volume ⋆[lsmul ℝ ℝ,volume] f := by
    funext p
    let T := (R p).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
    change T ((b.normed volume ⋆[lsmul ℝ ℝ,volume] f) 0) = _
    rw [convolution_def,convolution_def,← T.integral_comp_comm
      (b.hasCompactSupport_normed.convolutionExists_left _ b.continuous_normed hi 0)]
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only [ContinuousLinearMap.lsmul_apply,map_smul,zero_sub]
    exact congrArg (b.normed volume q • ·)
      ((DFunLike.congr_fun (hR.add p (-q)) x).symm.trans (by rw [← sub_eq_add_neg]))
  unfold Regular
  rw [he]
  exact b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed hi

theorem dense (hR : Shift R) : Dense {x | Regular R x} := by
  intro x
  let b (n : ℕ) : ContDiffBump (0 : ℝ × ℂ) :=
    let r : ℝ := 1/((n:ℝ)+1)
    have hr : 0 < r := by unfold r; positivity
    ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hx := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure (ℝ × ℂ))) hb (hR.strong x) 0
  rw [hR.zero] at hx
  exact mem_closure_of_tendsto hx (.of_forall fun n => smooth hR x (b n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Conserve
end
