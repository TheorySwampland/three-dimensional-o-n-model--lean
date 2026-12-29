module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Correlation

/-! The decoded label gives a single bounded predictor for each
inner test, valid for every exterior weight. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open MeasureTheory Filter
open Plane.Bridge (Config)
open Recovery.Relay.Label (forecast decode)

theorem estimate_predictor {K : Type} [Fintype K] {ν : ProbabilityMeasure Config}
    {D Y : MeasurableSpace Config} {b : Config → K} {η : ℝ}
    (h : Entry.Estimate ν D ⊥ Y b η) (hd : D ≤ MeasurableSpace.pi) (hy : Y ≤ MeasurableSpace.pi) :
    letI : MeasurableSpace Config := MeasurableSpace.pi
    ∀ {N : ℕ} {f : Config → K → Fin (N+1)}, Measurable[D] f →
      (∑ k, ∫ x, |forecast ν.toMeasure D b k x - decode N (f x k)| ∂ν.toMeasure) ≤ η + η →
      ∀ {d : Config → ℝ}, Measurable[D] d → (∀ x, 0 ≤ d x ∧ d x ≤ 1) →
        ∃ c : (K → Fin (N+1)) → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧
          ∀ w : Config → ℝ, Measurable[Y] w → (∀ᵐ x ∂ν.toMeasure, |w x| ≤ 1) →
            |∫ x, (d x - c (f x)) * w x ∂ν.toMeasure| ≤ 10*η := by
  intro N f hf hs d hdm hb
  let _ : MeasurableSpace Config := MeasurableSpace.pi
  obtain ⟨c,hc,he⟩ := condExp_code (ν := ν) (hf.mono hd le_rfl) (hdm.mono hd le_rfl) hb
  refine ⟨c,hc,fun w hw hwb => ?_⟩
  have hEq : (∫ x, (d x - c (f x)) * w x ∂ν.toMeasure) =
      ∫ x, (d x - (ν.toMeasure[d | MeasurableSpace.comap f inferInstance]) x) * w x ∂ν.toMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [he] with x hx
    rw [hx]
    rfl
  rw [hEq]
  exact estimate_correlation h hd hy hf hs hdm hb hw hwb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
