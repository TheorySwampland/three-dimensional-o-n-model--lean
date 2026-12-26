module

public import ONModel3D.StatisticalMechanics.Cylinder.Model.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Character.Group
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity of the stabilizer test, including the case of a
varying test function and a varying group argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model

open Filter MeasureTheory
open Restriction (H)
open Character (haar)
open scoped ComplexConjugate InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {ρ c B ε : ℝ}

theorem continuous_trace (hR : IsType R) (A : Module.End ℂ (Carrier d)) :
    Continuous (fun g : GroupO N => LinearMap.trace ℂ _ (R g * A)) :=
  Character.continuous_trace (A := fun g => R g * A) fun x => hR.2.1 (A x)

theorem continuous_test (hR : IsType R) (A : Module.End ℂ (Carrier d)) {f : H N → ℂ}
    (hf : Continuous f) :
    Continuous (fun z : GroupO N × H N =>
      conj (LinearMap.trace ℂ _ (R (z.1 * z.2.val) * A)) * f z.2) :=
  (Complex.continuous_conj.comp ((continuous_trace hR A).comp
    (continuous_fst.mul (continuous_subtypeVal.comp continuous_snd)))).mul (hf.comp continuous_snd)

theorem continuous_K (hR : IsType R) (A : Module.End ℂ (Carrier d)) {f : H N → ℂ}
    (hf : Continuous f) : Continuous (fun g => K R g A f) := by
  let F (g : GroupO N) (h : H N) := conj (LinearMap.trace ℂ _ (R (g * h.val) * A)) * f h
  have hu : Continuous (Function.uncurry F) := continuous_test hR A hf
  simpa only [Measure.restrict_univ, K, F] using
    continuous_parametric_integral_of_continuous (μ := haar (H N)) hu isCompact_univ

theorem continuous_joint {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (hR : IsType R) (A : Module.End ℂ (Carrier d))
    {g : X → GroupO N} (hg : Continuous g) {f : X → H N → ℂ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => K R (g x) A (f x) := by
  let F (x : X) (h : H N) := conj (LinearMap.trace ℂ _ (R (g x * h.val) * A)) * f x h
  have hu : Continuous (Function.uncurry F) :=
    (Complex.continuous_conj.comp ((continuous_trace hR A).comp
      ((hg.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)))).mul hf
  simpa only [Measure.restrict_univ, K, F] using
    continuous_parametric_integral_of_continuous (μ := haar (H N)) hu isCompact_univ

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Model
end
