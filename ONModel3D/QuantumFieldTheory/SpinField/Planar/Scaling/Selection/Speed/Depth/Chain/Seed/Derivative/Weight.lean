module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Rule

/-! Shift the real tests to each initial lattice cell before the
scale variation. Finite-word weights are analytic functions of
these translated samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory Reference Recovery.Letter
open UniqueCFT.Report (Law)
open scoped Classical Topology

def shifted (i : Site) (f : RealTest) : RealTest :=
  SchwartzMap.compSubConstCLM ℝ (fun j => (i j : ℝ)) f

theorem translate_component (i : Site) (j : Fin 2) (f : RealTest) :
    Reference.translate i (componentTest (N := 2) j f) =
      componentTest (N := 2) j (shifted i f) := by
  apply SchwartzMap.ext
  intro x
  rfl

variable {A I : Type} [Fintype A] [Fintype I]
    (T : Tag.Vector I → Law A) (V : Finset Site) (x : ↥V → A)

/-- Conditional probability given the magnetic windows of all cells. -/
def weight (y : ↥V → Tag.Vector I) : ℝ := ∏ i, (T (y i)).mass (x i)

theorem analytic_weight (h : ∀ a y, AnalyticAt ℝ (fun z => (T z).mass a) y)
    (y : ↥V → Tag.Vector I) : AnalyticAt ℝ (weight T V x) y := by
  exact Finset.analyticAt_fun_prod _ fun i _ => (h (x i) _).comp
    ((ContinuousLinearMap.proj i : (↥V → Tag.Vector I) →L[ℝ] Tag.Vector I).analyticAt y)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}

omit [Fintype I] in
theorem entries_weight (hS : IsRawField S) (p : RealTest) (c : Spacing)
    (f : I → RealTest) (hT : ∀ a, Continuous fun y => (T y).mass a) (s : ℝ) :
    entries ((Meet.Restart.Vector.reader f T hT).sensor.draw
      ((law ν S (probeUnit ν S p) (Speed.spacing s)).map (fun ω => c.val • ω))) V x =
    ∫ σ, weight T V x (fun i k => c.val * ((probeUnit ν S p (Speed.spacing s)).val *
      S (Speed.spacing s) σ (componentTest (N := 2) k.2 (shifted i.val (f k.1)))))
        ∂ν.toMeasure := by
  let U := Meet.Restart.Vector.reader f T hT
  have hm : Measurable fun ω => ∏ i : ↥V, (U.sensor.read ω i).mass (x i) :=
    Finset.measurable_prod _ fun i _ => U.sensor.measurable _ _
  rw [← law_scale hS p c,Sensor.draw_entries,law,ProbabilityMeasure.toMeasure_map,
    integral_map (lattice_scaled hS _ _).1.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun σ => Finset.prod_congr rfl fun i _ => ?_)
  refine congrArg (fun y => (T y).mass (x i)) (funext fun k => ?_)
  simp only [Meet.Restart.Vector.read,ContinuousLinearMap.comp_apply,translate_component,
    smul_apply,smul_eq_mul,scale,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
