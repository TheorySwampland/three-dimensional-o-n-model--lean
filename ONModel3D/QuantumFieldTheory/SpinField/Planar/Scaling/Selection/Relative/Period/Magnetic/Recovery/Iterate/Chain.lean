module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Iterate.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power

/-! The derivative of a single update agrees with the second
component of the tangent update on a neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate

open Filter
open scoped Topology
open Network.Flow (analytic_apply)

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Z × E → E} {x y : Z → E} (v : Z)

def lift (v : Z) (x : Z → E) (z : Z) := (x z,fderiv ℝ x z v)

theorem analytic_lift (hx : AnalyticAt ℝ x 0) : AnalyticAt ℝ (lift v x) 0 :=
  hx.prod (analytic_apply hx.fderiv analyticAt_const)

theorem chain (hx : AnalyticAt ℝ x 0) (hf : AnalyticAt ℝ f (0,x 0))
    (he : y =ᶠ[𝓝 0] fun z => f (z,x z)) :
    lift v y =ᶠ[𝓝 0] fun z => tangent f v (z,lift v x z) := by
  have ht : Tendsto (fun z => (z,x z)) (𝓝 0) (𝓝 (0,x 0)) :=
    tendsto_id.prodMk_nhds hx.continuousAt
  filter_upwards [he,he.fderiv (𝕜 := ℝ),hx.eventually_analyticAt,
    ht.eventually hf.eventually_analyticAt] with z hz hd ha hb
  have hu := hb.differentiableAt.hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk ha.differentiableAt.hasFDerivAt)
  exact Prod.ext hz (DFunLike.congr_fun (hd.trans hu.fderiv) v)

theorem affine (hx : AnalyticAt ℝ x 0) (hf : AnalyticAt ℝ f (0,x 0))
    (he : y =ᶠ[𝓝 0] fun z => f (z,x z)) :
    fderiv ℝ y 0 v = fiber f (0,x 0) (fderiv ℝ x 0 v) + fderiv ℝ f (0,x 0) (v,0) := by
  have hh := congrArg Prod.snd (chain v hx hf he).eq_of_nhds
  refine hh.trans ?_
  change fderiv ℝ f (0,x 0) (v,fderiv ℝ x 0 v) =
    fderiv ℝ f (0,x 0) (0,fderiv ℝ x 0 v) + fderiv ℝ f (0,x 0) (v,0)
  rw [← map_add,Prod.mk_add_mk,zero_add,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate
end
