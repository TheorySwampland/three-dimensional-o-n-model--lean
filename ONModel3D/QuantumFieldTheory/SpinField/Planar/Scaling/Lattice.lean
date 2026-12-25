module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice

/-! The raw Riemann sum and its deterministic multiples, including coarse meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical Filter MeasureTheory
open scoped Topology

theorem tendsto_spacing_zero : Tendsto (fun a : Spacing => a.val) atBot (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun a => hx.trans a.property,
    fun x hx => ?_⟩
  exact (eventually_lt_atBot (⟨x, hx⟩ : Spacing)).mono fun _ h => h

theorem lattice_scaled {S : LatticeFamily} (hS : IsRawField S) (z : Spacing → Spacing) :
    IsLatticeField z (fun a σ => (z a).val • S a σ) := by
  refine fun a => ⟨(continuous_const_smul _).measurable.comp (hS a).1, fun σ f => ?_⟩
  apply (((hS a).2 σ f).mul_left (z a).val).congr_fun
  intro x
  dsimp only
  rw [mul_one, ← mul_assoc, mul_comm (z a).val]

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) {S : LatticeFamily}

theorem integrable_law (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (n : ℕ) (f : Fin n → SpinTest 2) :
    Integrable (fun ω : Field 2 => ∏ i, ω (f i)) (law ν S z a).toMeasure :=
  (lattice_scaled hS z).integrable_product ν a f

theorem second_law (hS : IsRawField S) (z : Spacing → Spacing) (p : RealTest) (a : Spacing) :
    (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂(law ν S z a).toMeasure) =
      ((z a).val * probeNorm ν S p a) ^ 2 := by
  have h := (lattice_scaled hS z).mixedMoment_map ν a
    (fun _ : Fin 2 => componentTest 0 p)
  rw [mul_pow, probeNorm, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  simpa only [law, mixedMoment, Fin.prod_const, smul_apply, smul_eq_mul, mul_pow,
    integral_const_mul] using h

theorem law_change (hS : IsRawField S) (z w : Spacing → Spacing) (a : Spacing) :
    law ν S w a =
      (law ν S z a).map (fun ω => ((w a).val / (z a).val) • ω) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [law, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_const_smul _).measurable ((lattice_scaled hS z) a).1]
  simp only [Function.comp_def, smul_smul, div_mul_cancel₀ _ (z a).property.ne']

theorem law_change_probe (hS : IsRawField S) (w : Spacing → Spacing) {p : RealTest}
    {a : Spacing} (ha : 0 < probeNorm ν S p a) :
    law ν S w a =
      (law ν S (probeUnit ν S p) a).map (fun ω => ((w a).val * probeNorm ν S p a) • ω) := by
  rw [law_change ν hS (probeUnit ν S p) w a]
  simp only [probeUnit, dite_eq_left ha, div_inv_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
end
