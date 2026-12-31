module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Probe
public import UniqueCFT.Observation.CellLaw

/-! Convert a finite positive law with measurable parameters into
a kernel of a recorded observation. Both its normalization and its
expectation are pointwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset MeasureTheory ProbabilityTheory
open UniqueCFT.Report (Law)
open scoped Classical ENNReal ProbabilityTheory

namespace Lottery

variable {X Y F : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {p : X → Law F} {g : X → F → Y}

def lawMeasure (a : Law F) : Measure F := UniqueCFT.Observation.finiteLaw a.mass

omit [MeasurableSingletonClass F] in
instance (a : Law F) : IsProbabilityMeasure (lawMeasure a) :=
  UniqueCFT.Observation.finiteLaw_probability (fun i => (a.positive i).le) a.total

def ticket (hp : ∀ a, Measurable fun x => (p x).mass a) (hg : ∀ a, Measurable fun x => g x a) :
    Kernel X Y := by
  refine ⟨fun x => (lawMeasure (p x)).map (g x),Measure.measurable_of_measurable_coe _ ?_⟩
  intro s hs
  have he (x : X) : (lawMeasure (p x)).map (g x) s =
      ∑ a, ENNReal.ofReal ((p x).mass a) * s.indicator 1 (g x a) := by
    rw [Measure.map_apply (measurable_of_finite _) hs]
    simp only [lawMeasure,UniqueCFT.Observation.finiteLaw,Measure.sum_apply_of_countable,
      smul_apply,Measure.dirac_apply,smul_eq_mul,tsum_fintype]
    exact sum_congr rfl fun a _ => by simp [Set.indicator]
  simp_rw [he]
  exact Finset.measurable_sum _ fun a _ =>
    (hp a).ennreal_ofReal.mul ((measurable_one.indicator hs).comp (hg a))

variable (hp : ∀ a, Measurable fun x => (p x).mass a) (hg : ∀ a, Measurable fun x => g x a)

instance normalized : IsMarkovKernel (ticket hp hg) :=
  ⟨fun x => (Measure.isProbabilityMeasure_map_iff
    (measurable_of_finite (g x)).aemeasurable).mpr inferInstance⟩

theorem ticket_mean (x : X) (f : Y → ℝ) (hf : Measurable f) :
    (∫ y, f y ∂ticket hp hg x) = (p x).mean (fun a => f (g x a)) :=
  (integral_map (measurable_of_finite (g x)).aemeasurable hf.aestronglyMeasurable).trans
    (UniqueCFT.Observation.integral_finiteLaw (fun i => ((p x).positive i).le) _)

theorem ticket_eq {x y : X} (h : p x = p y) (he : ∀ a, g x a = g y a) :
    ticket hp hg x = ticket hp hg y := by
  change (lawMeasure (p x)).map (g x) = (lawMeasure (p y)).map (g y)
  rw [h,funext he]

end Lottery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
