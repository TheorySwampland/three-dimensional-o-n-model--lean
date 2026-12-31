module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Power.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power

/-! Append one directional derivative to a parameter-dependent
iteration. Its linearization at the fixed point is triangular. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate

open ContinuousLinearMap (inr fst snd)
open Network.Flow (analytic_apply)

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Z × E → E} {z : Z} {a : E}

def fiber (f : Z × E → E) (p : Z × E) : E →L[ℝ] E :=
  (fderiv ℝ f p).comp (inr ℝ Z E)

def tangent (f : Z × E → E) (v : Z) (p : Z × E × E) :=
  (f (p.1,p.2.1), fderiv ℝ f (p.1,p.2.1) (v,p.2.2))

theorem analytic [CompleteSpace E] (h : AnalyticAt ℝ f (z,a)) (v : Z) (b : E) :
    AnalyticAt ℝ (tangent f v) (z,a,b) := by
  have hp : AnalyticAt ℝ (fun p : Z × E × E => (p.1,p.2.1)) (z,a,b) :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have hq : AnalyticAt ℝ (fun p : Z × E × E => (v,p.2.2)) (z,a,b) :=
    analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)
  exact (h.comp_of_eq hp rfl).prod (analytic_apply (h.fderiv.comp_of_eq hp rfl) hq)

theorem fiber_deriv (h : AnalyticAt ℝ f (z,a)) :
    HasFDerivAt (fun y => f (z,y)) (fiber f (z,a)) a :=
  h.differentiableAt.hasFDerivAt.comp a (hasFDerivAt_prodMk_right z a)

theorem tangent_series [CompleteSpace E] (h : AnalyticAt ℝ f (z,a)) (v : Z) (b : E)
    (hs : Summable fun k : ℕ => ‖fiber f (z,a) ^ k‖) :
    Summable fun k : ℕ => ‖fiber (tangent f v) (z,a,b) ^ k‖ := by
  have hd := fiber_deriv (analytic h v b)
  apply Power.block hs
  · have hi := (fst ℝ E E).hasFDerivAt.comp (a,b) hd
    have hπ : HasFDerivAt (@Prod.fst E E) (fst ℝ E E) (a,b) := hasFDerivAt_fst
    have hu : HasFDerivAt (fun y => f (z,y)) (fiber f (z,a)) (Prod.fst (a,b)) :=
      fiber_deriv h
    have hj := hu.comp (a,b) hπ
    have he := hi.unique hj
    exact fun x y => DFunLike.congr_fun he (x,y)
  have ht := ((snd ℝ E E).hasFDerivAt.comp (a,b) hd).comp b (hasFDerivAt_prodMk_right a b)
  have he := ht.unique ((fderiv ℝ f (z,a)).hasFDerivAt.comp b (hasFDerivAt_prodMk_right v b))
  exact fun y => DFunLike.congr_fun he y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate
end
