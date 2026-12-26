module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Complex
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Mixture
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Dependence on the recorded radii through the coupling table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram MeasureTheory

variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  (χ : E → XY.Charge V) (ξ : J → XY.Charge V)
  {A : E → ℝ} {b : J → ℝ}

open Decay.Growth.Chain (continuous_coupling continuous_partition)

theorem continuous_fourier (p : XY.Charge V) :
    Continuous (fun A => XY.fourier χ A p) :=
  (continuous_coupling χ p).div (continuous_partition χ)
    (fun _ => (XY.partition_pos _ _ _).ne')

theorem continuous_auxiliary (p : XY.Charge V) :
    Continuous (fun y : (E → ℝ) × (J → ℝ) => auxiliary χ ξ y.1 y.2 p) := by
  refine (continuous_fourier (Sum.elim χ ξ) p).comp
    (f := fun y : (E → ℝ) × (J → ℝ) => Sum.elim y.1 y.2) ?_
  refine continuous_pi fun i => ?_
  cases i with
  | inl e => exact (continuous_apply e).comp continuous_fst
  | inr j => exact (continuous_apply j).comp continuous_snd

omit [Fintype V] in
theorem continuous_score_table (v : E → Circle) :
    Continuous (fun y : (E → ℝ) × (V → Circle) => score χ y.1 v y.2) :=
  continuous_finsetSum _ fun e _ =>
    ((continuous_apply e).comp continuous_fst).mul
      ((XY.realTest (χ e) (v e)).continuous.comp continuous_snd)

theorem measurable_law : Measurable fun A => law χ A := by
  let f (A : E → ℝ) (θ : V → Circle) :=
    ENNReal.ofReal (Real.exp (score χ A 1 θ) / XY.partition χ A 1)
  have hf : Measurable (Function.uncurry f) :=
    ((continuous_score_table χ 1).rexp.measurable.div
      ((continuous_partition χ).comp continuous_fst).measurable).ennreal_ofReal
  exact measurable_withDensity (μ := XY.product V) hf

variable {Ω : Type*} [MeasurableSpace Ω] {U : Ω → E → ℝ} {W : Ω → J → ℝ}

theorem measurable_auxiliary (hU : Measurable U) (hW : Measurable W) (p : XY.Charge V) :
    Measurable fun ω => auxiliary χ ξ (U ω) (W ω) p :=
  (continuous_auxiliary χ ξ p).measurable.comp (hU.prodMk hW)

theorem measurable_auxiliaryLaw (hU : Measurable U) (hW : Measurable W) :
    Measurable fun ω => auxiliaryLaw χ ξ (U ω) (W ω) := by
  have h : Measurable fun ω => Sum.elim (U ω) (W ω) := by
    refine Measurable.of_eval fun i => ?_
    cases i with
    | inl e => exact (measurable_pi_apply e).comp hU
    | inr j => exact (measurable_pi_apply j).comp hW
  exact (measurable_law (Sum.elim χ ξ)).comp h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
