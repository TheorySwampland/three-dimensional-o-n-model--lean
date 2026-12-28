module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Posterior
public import Mathlib.Probability.Kernel.CondDistrib

/-! Identify the latent spin law of a private block experiment using
unnormalized probabilities of events. The conditional endpoints may
use additional private randomness depending on the observed word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {E U V A : Type} [MeasurableSpace E] [MeasurableSpace U] [MeasurableSpace V]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {c : Site} {L n : ℕ} {P : Sensor A c L} {ν : ProbabilityMeasure Ω}
    {μ : Measure E} [IsProbabilityMeasure μ]
    {x : E → U} {z : E → V} {R : E → Word A n}

theorem composed_real (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (K : Kernel Ω U) [IsMarkovKernel K] {D : Set U} (hD : MeasurableSet D) :
    (K ∘ₘ ρ).real D = ∫ σ, (K σ).real D ∂ρ := by
  rw [← integral_indicator_one hD,Measure.comp_eq_comp_const_apply]
  have h : Stress.Fixed.Gap.Report.Test (D.indicator (1 : U → ℝ)) 1 := by
    refine ⟨measurable_one.indicator hD,fun x => ?_⟩
    by_cases hx : x ∈ D <;> simp [hx]
  rw [Kernel.integral_comp (h.integrable _),Kernel.const_apply]
  simp_rw [integral_indicator_one hD]

structure Joint (P : Sensor A c L) (ν : ProbabilityMeasure Ω)
    (μ : Measure E) (x : E → U) (z : E → V) (R : E → Word A n)
    (left : Word A n → Kernel Ω U) (right : Word A n → Kernel Ω V) : Prop where
  left_markov : ∀ y, IsMarkovKernel (left y)
  right_markov : ∀ y, IsMarkovKernel (right y)
  event : ∀ y (D : Set (U × V)), MeasurableSet D →
    (μ.map (fun ω => (R ω,x ω,z ω))).real ({y} ×ˢ D) =
      ∫ σ, P.weight y σ * ((left y ×ₖ right y) σ).real D ∂ν.toMeasure

namespace Joint

variable {left : Word A n → Kernel Ω U} {right : Word A n → Kernel Ω V}
    (h : Joint P ν μ x z R left right)

omit [IsProbabilityMeasure μ] in
include h in
theorem records (hx : Measurable x) (hz : Measurable z) (hR : Measurable R) :
    P.Records ν (μ.map R) := by
  intro y
  let := h.left_markov y
  let := h.right_markov y
  have he := h.event y _ MeasurableSet.univ
  rw [map_measureReal_apply (hR.prodMk (hx.prodMk hz))
    ((measurableSet_singleton _).prod MeasurableSet.univ)] at he
  rw [map_measureReal_apply hR (measurableSet_singleton _)]
  simpa only [Sensor.mass,Set.mk_preimage_prod,Set.preimage_univ,Set.inter_univ,probReal_univ,
    mul_one] using he

variable [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace V] [Nonempty V]

include h in
theorem conditional (hx : Measurable x) (hz : Measurable z) (hR : Measurable R)
    (y : Word A n) :
    condDistrib (fun ω => (x ω,z ω)) R μ y =
      (left y ×ₖ right y) ∘ₘ P.posterior ν n y := by
  let := h.left_markov y
  let := h.right_markov y
  have hr := h.records hx hz hR
  have : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  ext D hD
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply mul_right_cancel₀ (P.mass_pos ν y).ne'
  have he := h.event y D hD
  rw [← compProd_map_condDistrib hR.aemeasurable (hx.prodMk hz).aemeasurable,
    measureReal_def, Measure.compProd_apply_prod (measurableSet_singleton _) hD,
    lintegral_singleton, ENNReal.toReal_mul] at he
  rw [← hr y]
  refine he.trans ?_
  rw [hr y, mul_comm, ← P.posterior_mean ν y]
  exact congrArg (P.mass ν y * ·) (composed_real (P.posterior ν n y)
    (left y ×ₖ right y) hD).symm

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
end
