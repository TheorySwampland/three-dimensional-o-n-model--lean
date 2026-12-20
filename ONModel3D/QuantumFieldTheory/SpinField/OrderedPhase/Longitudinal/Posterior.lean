module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RecordWeight
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Background

/-! For a fixed record, its likelihood times the axial field differs
from the admissible site weight by a positive constant. Normalization
cancels this record-dependent factor. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical.Charge

private theorem tilted_eq_of_factor {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {c : ℝ} (hc : c ≠ 0) (he : ∀ x, Real.exp (g x) = c * Real.exp (f x)) :
    μ.tilted f = μ.tilted g := by
  simp only [Measure.tilted,he,integral_const_mul,mul_div_mul_left _ _ hc]

variable {N : ℕ+} {i j : Fin N} {T : Type} [AddCommGroup T] [Fintype T]

theorem posterior_eq_tilted (β : ℝ) (π : Site →+ T) (u v : Residual i j) (k h : T → ℝ)
    {F : ℝ → ℝ} (hF : IsRecordResponse F) (ω : T → Sparse.Record)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (backgroundLaw β π (admissible_recordSiteWeight u k hF ω)).toMeasure.tilted (axisSum v.val h) =
      ((torusLaw N β π).toMeasure.tilted (fun η => axisSum u.val k η + axisSum v.val h η)).tilted
        (fun η => Real.log (Sparse.recordWeight p (fun t => F ((η t).val u.val)) ω)) := by
  let W := chargeWeight β π i j (recordSiteWeight u k F ω)
  let L (η : T → Spin N) := Sparse.recordWeight p (fun t => F ((η t).val u.val)) ω
  have hg := admissible_recordSiteWeight u k hF ω
  have hw (η) : 0 < W η := hg.weight_pos β π η
  have hrate := recordRate_pos hp ω
  have hl (η) : 0 < L η := by
    have hpos : 0 < L η * Real.exp (axisSum u.val k η) * torusWeight β π η :=
      (mul_pos hrate (hw η)).trans_eq (recordWeight_mul_torusWeight β π u k F ω p η).symm
    exact pos_of_mul_pos_left (pos_of_mul_pos_left hpos (Real.exp_pos _).le) (Real.exp_pos _).le
  have hW : Integrable (fun η => Real.exp (Real.log (W η))) (spinProduct N T) := by
    simp only [Real.exp_log (hw _)]
    exact (hg.continuous_weight β π).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ha : Integrable (fun η => Real.exp (axisSum u.val k η + axisSum v.val h η))
      (torusLaw N β π).toMeasure :=
    ((continuous_axisSum u.val k).add (continuous_axisSum v.val h)).rexp.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have ht : (torusLaw N β π).toMeasure =
      (spinProduct N T).tilted (fun η => β * torusEnergy π η) := rfl
  rw [tilted_tilted ha,ht,tilted_tilted (f := fun η => β * torusEnergy π η)
    (integrable_torusWeight N β π)]
  change ((spinProduct N T).tilted (fun η => Real.log (W η))).tilted (axisSum v.val h) = _
  rw [tilted_tilted hW]
  refine tilted_eq_of_factor hrate.ne' fun η => ?_
  change Real.exp (β * torusEnergy π η +
    (axisSum u.val k η + axisSum v.val h η + Real.log (L η))) =
    recordRate p ω * Real.exp (Real.log (W η) + axisSum v.val h η)
  simp only [Real.exp_add,Real.exp_log (hl η),Real.exp_log (hw η)]
  rw [← mul_assoc (recordRate p ω),show recordRate p ω * W η =
    L η * Real.exp (axisSum u.val k η) * Real.exp (β * torusEnergy π η) from
      (recordWeight_mul_torusWeight β π u k F ω p η).symm]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
