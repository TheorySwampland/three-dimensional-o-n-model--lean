module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Private
import Mathlib.Analysis.Analytic.Constructions

/-! A finite reading can be averaged over the base law before or after extracting a coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Finset hiding expect
open UniqueCFT.Observation

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {V : Finset Site} {F : (Site → A) → ℂ → ℂ}

def complete (V : Finset Site) (x : ↥V → A) (i : Site) : A :=
  if h : i ∈ V then x ⟨i,h⟩ else Classical.choice inferInstance

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem complete_eq {B : Type*} {f : (Site → A) → B} (hf : DependsOn f (V : Set Site))
    (w : Site → A) : f w = f (complete V (V.restrict w)) := by
  refine hf fun i hi => ?_
  rw [complete,dite_eq_left (Finset.mem_coe.mp hi)]
  rfl

def scan (p : Letters A) (F : (Site → A) → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ w, F w z ∂p.toMeasure

theorem scan_eq (p : Letters A) (hf : DependsOn F (V : Set Site)) :
    scan p F = ∑ x : ↥V → A, fun z => (entries p V x:ℂ) * F (complete V x) z := by
  funext z
  rw [scan,Finset.sum_apply]
  let f := fun x => F (complete V x) z
  have hi := integral_map (μ := p.toMeasure) (measurable_restrict V).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable
  rw [integral_fintype (Integrable.of_finite)] at hi
  refine (integral_congr_ae (.of_forall fun w => congrFun (complete_eq hf w) z)).trans
    (hi.symm.trans ?_)
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.real_smul,Measure.real_def,Measure.map_apply (measurable_restrict V)
    (measurableSet_singleton x)]
  rfl

theorem scan_analytic (p : Letters A) (hf : DependsOn F (V : Set Site)) {z : ℂ}
    (ha : ∀ w, AnalyticAt ℂ (F w) z) : AnalyticAt ℂ (scan p F) z := by
  rw [scan_eq p hf]
  exact Finset.analyticAt_sum _ fun x _ => analyticAt_const.mul (ha _)

theorem scan_jet (p : Letters A) (hf : DependsOn F (V : Set Site))
    (ha : ∀ w, AnalyticAt ℂ (F w) 0) (k : ℕ) :
    jet (scan p F) k = expect p (fun w => jet (F w) k) := by
  rw [scan_eq p hf,jet_sum Finset.univ (fun x z => (entries p V x:ℂ) * F (complete V x) z)
    (fun x _ => analyticAt_const.mul (ha _))]
  simp only [jet_const]
  exact (expect_word (V := V) (F := fun x => jet (F (complete V x)) k)
    (fun w => congrArg (fun g => jet g k) (complete_eq hf w)) p).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
