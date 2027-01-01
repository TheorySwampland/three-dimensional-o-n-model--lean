module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Cauchy.Disk
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! If a reading agrees in two directions along a whole affine
line, its two directional derivatives also agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f : E → F} {a : E}

private theorem affine (hf : AnalyticAt ℂ f a) (L : F →L[ℂ] H) (x : E) :
    HasFDerivAt (𝕜 := ℂ) (fun t : ℂ => L (f (a+t • x)))
      (L.comp ((fderiv ℂ f a).comp ((ContinuousLinearMap.id ℂ ℂ).smulRight x))) 0 := by
  let g := (ContinuousLinearMap.id ℂ ℂ).smulRight x
  have he : HasFDerivAt (fun t => a + g t) g 0 := g.hasFDerivAt.const_add _
  have ht : HasFDerivAt f (fderiv ℂ f a) (a+g 0) := by
    rw [map_zero,add_zero]
    exact hf.differentiableAt.hasFDerivAt
  exact L.hasFDerivAt.comp 0 (ht.comp 0 he)

theorem directional (hf : AnalyticAt ℂ f a) (L : F →L[ℂ] H) {x y : E}
    (h : ∀ t : ℂ, L (f (a+t • x)) = L (f (a+t • y))) :
    L (fderiv ℂ f a x) = L (fderiv ℂ f a y) := by
  have ht := affine hf L x
  rw [show (fun t : ℂ => L (f (a+t • x))) = fun t => L (f (a+t • y)) from funext h] at ht
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply,one_smul] using
      DFunLike.congr_fun (ht.unique (affine hf L y)) (1:ℂ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
