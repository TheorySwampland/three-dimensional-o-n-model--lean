module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Regular
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.NormNum

/-! Read three derivatives through any continuous linear observation.
The same data are used for a coordinate and the full microscopic map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local

open ContinuousLinearMap (compL)
open Reference.Tuning
open scoped Classical

variable {X W V : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → W} {R C : ℝ}

structure Triple (f : X → W) where
  D : X → X →L[ℝ] W
  A : X → X →L[ℝ] X →L[ℝ] W
  first : ∀ x, HasFDerivAt f (D x) x
  second : ∀ x, HasFDerivAt D (A x) x
  third : Differentiable ℝ A

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 720000

namespace Triple

def of_smooth (h : ContDiff ℝ 3 f) : Triple f := by
  have h₁ : ContDiff ℝ 2 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := h₁.fderiv_right (by norm_num)
  exact ⟨_,_,fun x => (h.differentiable (by norm_num) x).hasFDerivAt,
    fun x => (h₁.differentiable (by norm_num) x).hasFDerivAt,
    h₂.differentiable (by norm_num)⟩

variable (p : Triple f)

def after (L : W →L[ℝ] V) : Triple (L ∘ f) where
  D x := L.comp (p.D x)
  A x := (compL ℝ X _ _ L).comp (p.A x)
  first x := L.hasFDerivAt.comp x (p.first x)
  second x := (compL ℝ X _ _ L).hasFDerivAt.comp x (p.second x)
  third := (differentiable_const (compL ℝ X W V L)).clm_comp p.third

theorem regular (J : X →L[ℝ] W) (hr : 0 ≤ R) (hc : 0 ≤ C)
    (ha : ∀ x, ‖x‖ ≤ R+R → ‖p.A x‖ ≤ C)
    (hg : ∀ x, ‖x‖ ≤ R+R → ∀ y, ‖y‖ ≤ R+R → ‖p.A x - p.A y‖ ≤ C * ‖x-y‖) :
    Regular (fun x => J x + f x) (fun x => J + p.D x) R C :=
  ⟨hr,hc,(fun x _ => J.hasFDerivAt.add (p.first x)),p.A,
    (fun x hx => ⟨(p.second x).const_add J,ha x hx⟩),hg⟩

end Triple

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local
end
