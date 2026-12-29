module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Average
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Integrate one overlap on a cell of the conditioning record. This
keeps the unnormalized probabilities and includes zero-mass cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open MeasureTheory Set
open Recovery.Block.Variation (cell measurable_cell)

variable {Ω I : Type} [m : MeasurableSpace Ω] [mI : MeasurableSpace I]
    [MeasurableSingletonClass I] {μ : Measure Ω} {f g : Ω → ℝ} {u : Ω → I}

omit [MeasurableSingletonClass I] in
private theorem constant (μ : Measure Ω) (u : Ω → I) (f : Ω → ℝ) (k : I) :
    ∃ c, EqOn (μ[f | mI.comap u]) (fun _ => c) (cell u k) := by
  by_cases h : (cell u k).Nonempty
  · obtain ⟨x,hx⟩ := h
    refine ⟨μ[f | mI.comap u] x, fun y hy => ?_⟩
    exact stronglyMeasurable_condExp.factorsThrough (Eq.trans hy (Eq.symm hx))
  exact ⟨0, fun x hx => (h ⟨x,hx⟩).elim⟩

variable [IsFiniteMeasure μ]

theorem cell_overlap (hu : Measurable u) (hf : Integrable f μ) (hg : Integrable g μ) (k : I) :
    (∫ x in cell u k, overlap (μ[f | mI.comap u]) (μ[g | mI.comap u]) x ∂μ) =
      Real.sqrt (abs ((∫ x in cell u k, f x ∂μ) * ∫ x in cell u k, g x ∂μ)) := by
  obtain ⟨a,ha⟩ := constant μ u f k
  obtain ⟨b,hb⟩ := constant μ u g k
  have hc : MeasurableSet[mI.comap u] (cell u k) := ⟨{k}, measurableSet_singleton _, rfl⟩
  have he : EqOn (overlap (μ[f | mI.comap u]) (μ[g | mI.comap u]))
      (fun _ => Real.sqrt |a*b|) (cell u k) := fun x hx => by
    rw [overlap, ha hx, hb hx]
  rw [← setIntegral_condExp hu.comap_le hf hc, ← setIntegral_condExp hu.comap_le hg hc,
    setIntegral_congr_fun (measurable_cell hu k) he,
    setIntegral_congr_fun (measurable_cell hu k) ha,
    setIntegral_congr_fun (measurable_cell hu k) hb]
  simp only [setIntegral_const, smul_eq_mul]
  rw [mul_mul_mul_comm _ a, abs_mul (_ * _) (a*b), abs_of_nonneg (mul_self_nonneg (μ.real (cell u k))),
    Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self measureReal_nonneg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
