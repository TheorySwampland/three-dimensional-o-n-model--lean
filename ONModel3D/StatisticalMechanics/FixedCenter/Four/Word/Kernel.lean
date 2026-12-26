module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Measurable
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Both fixed-radius Gibbs measures define probability kernels on a measurable
record space. The complex prediction of any charge is measurable as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram MeasureTheory

variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  (χ : E → XY.Charge V) (ξ : J → XY.Charge V)
  {A : E → ℝ} {b : J → ℝ}
open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {U : Ω → E → ℝ} {W : Ω → J → ℝ}

def kernel (hU : Measurable U) : Kernel Ω (V → Circle) :=
  ⟨fun ω => law χ (U ω), (measurable_law χ).comp hU⟩

theorem kernel_apply (hU : Measurable U) (ω : Ω) : kernel χ hU ω = law χ (U ω) := rfl

instance kernel_markov (hU : Measurable U) : IsMarkovKernel (kernel χ hU) :=
  ⟨fun _ => probability_law _ _⟩

def auxiliaryKernel (hU : Measurable U) (hW : Measurable W) : Kernel Ω (V → Circle) :=
  ⟨fun ω => auxiliaryLaw χ ξ (U ω) (W ω), measurable_auxiliaryLaw χ ξ hU hW⟩

theorem auxiliaryKernel_apply (hU : Measurable U) (hW : Measurable W) (ω : Ω) :
    auxiliaryKernel χ ξ hU hW ω = auxiliaryLaw χ ξ (U ω) (W ω) := rfl

instance auxiliaryKernel_markov (hU : Measurable U) (hW : Measurable W) :
    IsMarkovKernel (auxiliaryKernel χ ξ hU hW) :=
  ⟨fun _ => probability_law _ _⟩

theorem measurable_prediction (κ : Kernel Ω (V → Circle)) (p : XY.Charge V) :
    Measurable fun ω => prediction (κ ω) p := by
  have h : Continuous fun θ => (p θ : ℂ) := continuous_subtypeVal.comp (map_continuous p)
  exact (h.stronglyMeasurable.integral_kernel (κ := κ)).measurable

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
