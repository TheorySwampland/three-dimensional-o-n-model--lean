module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! The dyadic restrictions of an analytic insertion field. A single
directional derivative changes the width by one level. Restricting
before taking this derivative agrees with restricting afterwards. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Filter
open Network.Flow (analytic_apply)
open scoped Topology

variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure Direction (ι X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  point : ℕ → X
  relax : ℕ → X →L[ℝ] X
  column : ℕ → ι → X → X
  base : ∀ n, relax n (point (n+1)) = point n
  analytic : ∀ n i, AnalyticAt ℝ (column n i) (point (n+1))
  compatible : ∀ n i, relax n ∘ column (n+1) i =ᶠ[𝓝 (point (n+2))] column n i ∘ relax (n+1)

namespace Direction

variable (d : Direction ι X) {n : ℕ} {f g : X → Y}

def step (n : ℕ) (i : ι) (f : X → Y) (x : X) : Y :=
  fderiv ℝ f (d.relax n x) (d.column n i x)

theorem tendsto (n : ℕ) : Tendsto (d.relax n) (𝓝 (d.point (n+1))) (𝓝 (d.point n)) := by
  simpa only [d.base] using (d.relax n).continuous.tendsto (d.point (n+1))

theorem pull_analytic (hf : AnalyticAt ℝ f (d.point n)) :
    AnalyticAt ℝ (f ∘ d.relax n) (d.point (n+1)) :=
  hf.comp_of_eq ((d.relax n).analyticAt _) (d.base n)

theorem step_analytic [CompleteSpace Y] (hf : AnalyticAt ℝ f (d.point n)) (i : ι) :
    AnalyticAt ℝ (d.step n i f) (d.point (n+1)) :=
  analytic_apply (d.pull_analytic hf.fderiv) (d.analytic n i)

theorem step_congr (hf : f =ᶠ[𝓝 (d.point n)] g) (i : ι) :
    d.step n i f =ᶠ[𝓝 (d.point (n+1))] d.step n i g := by
  filter_upwards [(d.tendsto n).eventually (hf.fderiv (𝕜 := ℝ))] with x hx
  exact DFunLike.congr_fun hx (d.column n i x)

theorem step_const (n : ℕ) (i : ι) (v : Y) : d.step n i (fun _ => v) = fun _ => 0 := by
  funext x
  rw [step,fderiv_const_apply]
  rfl

theorem step_id (n : ℕ) (i : ι) : d.step n i id = d.column n i := by
  funext x
  rw [step,fderiv_id]
  rfl

variable [CompleteSpace Y]

theorem step_pull (hf : AnalyticAt ℝ f (d.point n)) (i : ι) :
    d.step (n+1) i (f ∘ d.relax n) =ᶠ[𝓝 (d.point (n+2))]
      d.step n i f ∘ d.relax (n+1) := by
  filter_upwards [(d.tendsto (n+1)).eventually ((d.tendsto n).eventually hf.eventually_analyticAt),
    d.compatible n i] with x hx he
  rw [step,fderiv_comp _ hx.differentiableAt (d.relax n).differentiableAt,
    (d.relax n).fderiv,ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ f (d.relax n (d.relax (n+1) x))) he

theorem step_add (hf : AnalyticAt ℝ f (d.point n)) (hg : AnalyticAt ℝ g (d.point n)) (i : ι) :
    d.step n i (fun x => f x + g x) =ᶠ[𝓝 (d.point (n+1))]
      fun x => d.step n i f x + d.step n i g x := by
  filter_upwards [(d.tendsto n).eventually hf.eventually_analyticAt,
    (d.tendsto n).eventually hg.eventually_analyticAt] with x hx hy
  rw [step,fderiv_fun_add hx.differentiableAt hy.differentiableAt]
  rfl

theorem step_linear (hf : AnalyticAt ℝ f (d.point n)) (i : ι) (L : Y →L[ℝ] Z) :
    d.step n i (L ∘ f) =ᶠ[𝓝 (d.point (n+1))] L ∘ d.step n i f := by
  filter_upwards [(d.tendsto n).eventually hf.eventually_analyticAt] with x hx
  rw [step,fderiv_comp _ L.differentiableAt hx.differentiableAt,L.fderiv]
  rfl

theorem step_apply [CompleteSpace Z] {u : X → Y →L[ℝ] Z} (hu : AnalyticAt ℝ u (d.point n))
    (hf : AnalyticAt ℝ f (d.point n)) (i : ι) :
    d.step n i (fun x => u x (f x)) =ᶠ[𝓝 (d.point (n+1))]
      fun x => u (d.relax n x) (d.step n i f x) + d.step n i u x (f (d.relax n x)) := by
  filter_upwards [(d.tendsto n).eventually hu.eventually_analyticAt,
    (d.tendsto n).eventually hf.eventually_analyticAt] with x hx hy
  rw [step,fderiv_clm_apply hx.differentiableAt hy.differentiableAt]
  rfl

end Direction
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
