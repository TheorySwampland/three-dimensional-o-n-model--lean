module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! # Powers of integrals over independent spins

A finite product measure implements the copies. Its product formula and
Fubini apply at every natural order, including zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

open MeasureTheory Finset

theorem power_exchange {E : Type} [MeasurableSpace E] {ρ : Measure E} [SFinite ρ]
    (μ : Channel.State) (g : E → Channel.Field → ℝ) (k : ℕ)
    (hi : Integrable (fun p : (Fin k → Channel.Field) × E => ∏ i, g p.2 (p.1 i))
      ((Measure.pi fun _ => μ.toMeasure).prod ρ)) :
    Integrable (fun z => (∫ σ, g z σ ∂μ.toMeasure) ^ k) ρ ∧
      (∫ z, (∫ σ, g z σ ∂μ.toMeasure) ^ k ∂ρ) =
        ∫ ω : Fin k → Channel.Field, ∫ z, ∏ i, g z (ω i) ∂ρ ∂Measure.pi fun _ => μ.toMeasure := by
  have he (z : E) :
      (∫ σ, g z σ ∂μ.toMeasure) ^ k =
        ∫ ω : Fin k → Channel.Field, ∏ i, g z (ω i) ∂Measure.pi fun _ => μ.toMeasure := by
    conv_lhs => rw [← Fintype.card_fin k]
    exact (integral_fintype_prod_eq_pow (g z)).symm
  simp_rw [he]
  exact ⟨hi.integral_prod_right, (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica
end
