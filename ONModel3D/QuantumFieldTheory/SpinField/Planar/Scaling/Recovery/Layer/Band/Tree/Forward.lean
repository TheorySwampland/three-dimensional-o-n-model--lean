module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Joint

/-! Computing a joint atom in the original sampling order. The finite
sum uses the initial independent letters and the given block transition
probabilities, without any posterior versions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory ProbabilityTheory
open Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2

variable {A H U V : Type} [Fintype A] [Fintype H]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {c : Site} {L m n : ℕ} (P : Tree A H c L)
    (T : Finset Site) (x : Word H m → U) (z : Word A n → (↥T → A) → V)

theorem readout_mass (Q : Sensor H c L) (f : (↥T → H) → U) (σ : Ω) (u : U) :
    (readout Q T f σ).real {u} =
      ∑ h, (panel Q T σ).mass h * ({u} : Set U).indicator 1 (f h) := by
  rw [readout,Kernel.map_apply _ (measurable_of_finite _),
    ← integral_indicator_one (measurableSet_singleton _),
    integral_map (measurable_of_finite _).aemeasurable
      (measurable_one.indicator (measurableSet_singleton _)).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [coins_mass,smul_eq_mul]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem left_mass (hm : m ≤ n) (σ : Ω) (y : Word A n) (u : U) :
    P.output.weight y σ * (P.left x y σ).real {u} =
      ∑ h, P.history.weight h σ * (P.step h).mass y *
        ({u} : Set U).indicator 1 (x (extract hm h)) := by
  have he : P.left x y σ = readout (P.reverse y) (box n) (x ∘ extract hm) σ := by
    rw [left,readout,readout,Kernel.map_apply _ (measurable_of_finite _),
      Kernel.map_apply _ (measurable_of_finite _),← projection _ hm,
      Measure.map_map (measurable_of_finite x) (measurable_of_finite (extract (B := H) hm))]
  rw [he,readout_mass,Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ =>
    (mul_assoc _ _ _).symm.trans (congrArg
      (· * ({u} : Set U).indicator 1 (x (extract hm h))) (P.reverse_mass σ y h))

theorem forward (ν : ProbabilityMeasure Ω) (hm : m ≤ n)
    (y : Word A n) (u : U) (v : V) :
    (P.sample T x z ν).real {(y,u,v)} = ∫ σ,
      (∑ h, P.history.weight h σ * (P.step h).mass y *
        ({u} : Set U).indicator 1 (x (extract hm h))) *
      (∑ t, (panel P.output T σ).mass t * ({v} : Set V).indicator 1 (z y t)) ∂ν.toMeasure := by
  rw [← Set.singleton_prod_singleton,← Set.singleton_prod_singleton,
    P.event T x z ν y (by measurability)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [Kernel.prod_apply,measureReal_prod_prod,← mul_assoc,P.left_mass x hm σ y u,
    right,readout_mass]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
