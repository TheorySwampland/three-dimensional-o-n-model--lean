module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Experiment

/-! The same spin draw feeds both the restart and the original
trial. Their conditional private laws agree also on observables
which can depend on any of these retained spins. -/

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

def project (π : Pattern 2 a.region → Pattern 2 e.region) (u : a.State → e.State) :=
  Prod.map π u

theorem measurable (hp : Measurable π) :
    Measurable (project (a := a) (e := e) π u) :=
  (hp.comp measurable_fst).prodMk ((measurable_of_finite u).comp measurable_snd)

theorem mapped (hp : Measurable π) (hf : Bounded f) :
    Bounded (f ∘ project (a := a) (e := e) π u) :=
  ⟨hf.measurable.comp (measurable hp),fun _ => hf.lower _,fun _ => hf.upper _⟩

theorem projected (h : Projects a e u) (hp : Measurable π)
    (hr : ∀ σ, π (LayerBridge.Exterior.read a.region σ) = LayerBridge.Exterior.read e.region σ) (hf : Bounded f) :
    (∫ x, f (project (a := a) (e := e) π u x) ∂a.base.law) = ∫ x, f x ∂e.base.law := by
  refine (a.sample.mean _ (mapped hp hf)).trans (Eq.trans ?_ (e.sample.mean _ hf).symm)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Function.comp_apply,project,Prod.map_apply,hr]
  exact h.ordinary σ fun y => f (LayerBridge.Exterior.read e.region σ,y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
