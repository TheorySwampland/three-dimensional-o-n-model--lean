module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Project

/-! The physical tilt is evaluated before projection at exactly the
same input. Cancel the common scalar normalizer to transfer the
entire weighted product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer
open scoped Classical ProbabilityTheory

open Joining.Experiment (Projects Layout Extends)
open Growth.Private (Volume)
open LayerBridge.Exterior (read)
open Frontier (Bounded)
variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {a e : Volume ν B U m} {u : a.State → e.State}
    {π : Pattern 2 a.region → Pattern 2 e.region}
    {f : Pattern 2 e.region × e.State → ℝ}

open UniqueCFT.Report (Law)

private theorem mean (a : Volume ν B U m) {f : Pattern 2 a.region × a.State → ℝ}
    (hf : Bounded f) :
    (∫ x, a.tilt.factor x * f x ∂a.base.law) =
    ∫ σ, (a.book.law (LayerBridge.Exterior.read a.region σ)).mean
      (fun w => a.tilt.factor (LayerBridge.Exterior.read a.region σ,w) * f (LayerBridge.Exterior.read a.region σ,w)) ∂ν.toMeasure := by
  let q := fun x => a.tilt.factor x * f x / a.right
  have hq : Bounded q := by
    refine ⟨(a.tilt.measurable.mul hf.measurable).div_const _,fun x =>
      div_nonneg (mul_nonneg (a.tilt.positive x).le (hf.lower x)) a.tilt.upper.le,?_⟩
    exact fun x => (div_le_one a.tilt.upper).mpr
      ((mul_le_of_le_one_right (a.tilt.positive x).le (hf.upper x)).trans (a.tilt.bounds x).2)
  have he (x) : a.right*q x = a.tilt.factor x*f x := mul_div_cancel₀ _ a.tilt.upper.ne'
  have hm := congrArg (a.right * ·) (a.sample.mean _ hq)
  simp only [← integral_const_mul,← Law.mean_const_mul,he] at hm
  exact hm

theorem paid (h : Projects a e u) (hp : Measurable π)
    (hr : ∀ σ, π (LayerBridge.Exterior.read a.region σ) = LayerBridge.Exterior.read e.region σ) (hf : Bounded f) :
    (∫ x, f (project (a := a) (e := e) π u x) ∂a.weight.law) =
      ∫ x, f x ∂e.weight.law := by
  have ht : (∫ x, a.tilt.factor x ∂a.base.law) = ∫ x, e.tilt.factor x ∂e.base.law := by
    simpa only [mul_one] using h.weighted (fun _ => 1) (fun _ => by simp)
  unfold Volume.weight
  rw [a.tilt.law,e.tilt.law,integral_tilted,integral_tilted]
  simp only [Real.exp_log (a.tilt.positive _),Real.exp_log (e.tilt.positive _),
    smul_eq_mul,div_mul_eq_mul_div,integral_div,ht]
  refine congrArg (· / _) ((mean a (mapped hp hf)).trans (Eq.trans ?_ (mean e hf).symm))
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Function.comp_apply,project,Prod.map_apply,hr,h.tilted]
  exact h.ordinary σ fun y => e.tilt.factor (LayerBridge.Exterior.read e.region σ,y) * f (LayerBridge.Exterior.read e.region σ,y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
