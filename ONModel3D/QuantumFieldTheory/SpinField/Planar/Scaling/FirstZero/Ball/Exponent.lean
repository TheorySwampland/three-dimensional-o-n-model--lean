module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Full
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Ratio

/-! Changing the constant field unit preserves the scaling law.
Comparing a single nonzero second moment at dilation two then
identifies the exponent of every competing limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Collision MeasureTheory

private theorem exponent_eq {μ : FieldLaw 2} {d Δ : ℝ} (hn : IsNondegenerate μ)
    (hd : Scales μ d) (hs : Scales μ Δ) : d = Δ := by
  let r : Spacing := ⟨2, zero_lt_two⟩
  have he := congrArg (fun ρ : FieldLaw 2 =>
    ∫ ω, (ω (componentTest 0 plateau)) ^ 2 ∂ρ.toMeasure) ((hd r).symm.trans (hs r))
  rw [second_map_smul, second_map_smul] at he
  have hv := mul_right_cancel₀ (hn.2 0 plateau plateau_ne_zero).ne' he
  have hp := (pow_left_inj₀ (Real.rpow_pos_of_pos r.property _).le
    (Real.rpow_pos_of_pos r.property _).le two_ne_zero).mp hv
  exact sub_left_inj.mp ((Real.rpow_right_inj r.property (by norm_num [r])).mp hp)

theorem unique_exponent {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} (h : Input ν S z μ Δ) (η : FieldLaw 2) (he : IsCompetingLimit ν S η)
    (d : ℝ) : Scales η d ↔ d = Δ := by
  obtain ⟨c,rfl⟩ := competitors_multiple h.free h.raw plateau_ne_zero (full h) η μ he (competing h)
  have hc := h.adjust c
  exact ⟨fun hd => exponent_eq hc.nondegenerate hd hc.scales, fun e => e.symm ▸ hc.scales⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
