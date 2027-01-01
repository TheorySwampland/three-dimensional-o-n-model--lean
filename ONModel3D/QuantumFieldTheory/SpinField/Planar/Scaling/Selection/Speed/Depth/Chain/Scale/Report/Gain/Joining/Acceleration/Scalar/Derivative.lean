module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Axis
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Agreement of the two derivatives on real inputs forces
agreement on the full complexified input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {f : ℝ → E → F} {g : ℂ → Hull E → Hull F} {A : E →L[ℝ] F}

theorem on_real {T : Hull E →L[ℂ] Hull F}
    (h : ∀ x, T (embed E x) = embed F (A x)) (z : Hull E) : T z = extend A z := by
  rw [← decompose z,map_add,map_smul,map_add,map_smul,h,h,extend_embed,extend_embed]

theorem Form.partial_eq [CompleteSpace F] (h : Form f g)
    (hf : AnalyticAt ℝ (Function.uncurry f) 0)
    (ha : ∀ x, fderiv ℝ (Function.uncurry f) 0 (0,x) = A x) (z : Hull E) :
    fderiv ℂ (Function.uncurry g) 0 (0,z) = extend A z := by
  let H := (fderiv ℂ (Function.uncurry g) 0).comp (ContinuousLinearMap.inr ℂ ℂ (Hull E))
  let J : Hull E →L[ℂ] ℂ × Hull E := ContinuousLinearMap.inr ℂ ℂ (Hull E)
  have hx := h.analytic.differentiableAt.hasFDerivAt.comp_continuousLinearMap_of_eq J
    (show J 0 = 0 from map_zero _)
  have hd : HasFDerivAt (g 0) H 0 := hx
  have hr : HasFDerivAt (f 0) A 0 := by
    refine HasFDerivAt.congr_fderiv
      (hf.differentiableAt.hasFDerivAt.comp_continuousLinearMap_of_eq
        (ContinuousLinearMap.inr ℝ ℝ E) (map_zero _)) ?_
    exact ContinuousLinearMap.ext ha
  have he : (g 0) ∘ embed E = embed F ∘ (f 0) := by
    funext x
    simpa only [Function.comp_apply,ofReal_zero] using h.read 0 x
  have hh := (hd.restrictScalars ℝ).comp_continuousLinearMap_of_eq (embed E) (map_zero _)
  rw [he] at hh
  have ht := hh.unique ((embed F).hasFDerivAt.comp 0 hr)
  exact on_real (T := H) (A := A) (fun x => DFunLike.congr_fun ht x) z


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
