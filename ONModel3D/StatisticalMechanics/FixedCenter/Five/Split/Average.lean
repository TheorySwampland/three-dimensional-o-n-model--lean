module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Cross
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Plan

/-! Integration under a conditional density, including the complementary plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Split

open MeasureTheory LeeYang PhaseDiagram Finset
open Moderate.Coupling (tableSum tableSum_pos complement integral_complement)
open Moderate.Exchange (tableRatio tableGain one_le_tableRatio continuous_tableRatio)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {d : V → ℝ} {u v : E → V} {J s : E → ℝ}
  {f g : (V → ℝ) → ℝ}

def avg (d : V → ℝ) (f g : (V → ℝ) → ℝ) := ∫ w, g w ∂law d f

variable {U W : (V → ℝ) → ℝ}

namespace Weight
variable (hf : Weight d f) (h : Box d)
include hf h

theorem ae_mem : ∀ᵐ w ∂law d f, w ∈ Set.Icc 0 d :=
  (hf.hasDensity h).ae_mem measurableSet_Icc

theorem integrable (hU : ContinuousOn U (Set.Icc 0 d)) : Integrable U (law d f) := by
  have := hf.prob h
  have h₁ := hU.integrableOn_compact isCompact_Icc (μ := law d f)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (hf.ae_mem h)] at h₁

theorem mono (hU : ContinuousOn U (Set.Icc 0 d)) (hW : ContinuousOn W (Set.Icc 0 d))
    (huw : ∀ w ∈ Set.Icc 0 d, U w ≤ W w) : avg d f U ≤ avg d f W :=
  integral_mono_ae (hf.integrable h hU) (hf.integrable h hW) ((hf.ae_mem h).mono huw)

theorem add (hU : ContinuousOn U (Set.Icc 0 d)) (hW : ContinuousOn W (Set.Icc 0 d)) :
    avg d f (fun w => U w + W w) = avg d f U + avg d f W :=
  integral_add (hf.integrable h hU) (hf.integrable h hW)

theorem sub (hU : ContinuousOn U (Set.Icc 0 d)) (hW : ContinuousOn W (Set.Icc 0 d)) :
    avg d f (fun w => U w - W w) = avg d f U - avg d f W :=
  integral_sub (hf.integrable h hU) (hf.integrable h hW)

theorem const (a : ℝ) : avg d f (fun _ => a) = a := by
  have := hf.prob h
  simp [avg]

theorem avg_flip (hU : Continuous U) :
    avg d (fun w => f (d-w)) U = avg d f (fun w => U (d-w)) := by
  have hc : Continuous fun w => f w * U (d-w) :=
    hf.cont.mul (hU.comp (continuous_const.sub continuous_id))
  have he := mass_flip d hc
  simp only [mass,sub_sub_cancel] at he
  rw [avg,avg,hf.flip.integral h hU.continuousOn,hf.integral (g := fun w => U (d-w)) h
    ((hU.comp (continuous_const.sub continuous_id)).continuousOn),mass_flip d hf.cont]
  exact congrArg (· / mass d f) he

end Weight

theorem avg_mul (d : V → ℝ) (f U : (V → ℝ) → ℝ) (c : ℝ) :
    avg d f (fun w => c * U w) = c * avg d f U :=
  integral_const_mul _ _

theorem avg_neg (d : V → ℝ) (f U : (V → ℝ) → ℝ) :
    avg d f (fun w => -U w) = -avg d f U :=
  integral_neg _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Split
end
