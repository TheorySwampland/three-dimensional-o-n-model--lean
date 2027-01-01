module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Action

/-! A homogeneous analytic reading is equal to its differential
along the same ray. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure


open Finset
open scoped Classical

variable {I E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem homogeneous {f : E → F} (hf : AnalyticAt ℂ f 0) (x : E)
    (h : ∀ t : ℂ, f (t • x) = t • f x) : fderiv ℂ f 0 x = f x := by
  let i := (ContinuousLinearMap.id ℂ ℂ).smulRight x
  let j := (ContinuousLinearMap.id ℂ ℂ).smulRight (f x)
  have ht := hf.differentiableAt.hasFDerivAt.comp_continuousLinearMap_of_eq i (map_zero i)
  have he : f ∘ i = j := funext h
  rw [he] at ht
  simpa only [ContinuousLinearMap.comp_apply,i,j,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply,one_smul] using
      DFunLike.congr_fun (ht.unique (j.hasFDerivAt (x := 0))) 1

theorem lone {t : Finset I} {P : I → Type*} [∀ j, NormedAddCommGroup (P j)]
    [∀ j, NormedSpace ℂ (P j)] (f : ContinuousMultilinearMap ℂ (fun i : t => P i.val) F)
    (ht : t.card = 1) (z : ℂ) (v : ∀ i : t, P i.val) :
    f (fun i => z • v i) = z • f v := by
  rw [f.map_smul_univ (fun _ => z) v]
  simp [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
