module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Unit

/-! Common bounds for the initial strip and each subsequent shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace

open Filter Scaling.Record
open Contact (Annulus)

def Rates (V : Annulus) : Prop :=
  ∃ (d t₀ : ℕ) (κ C : ℝ), 0 < κ ∧ 0 < C ∧
    ∀ (τ : Length.Band) (v : ℕ), t₀ ≤ v → (2 : ℝ)^v * Thermal.m τ ≤ 1 →
      ∀ᶠ N in atTop,
        exposure τ v (strip (N := N) V v (d+1)) ≤
          ENNReal.ofReal (C * ((2 : ℝ)^v)^(-κ)) * capital τ v ∧
        ∀ j t : ℕ, j+t = v → t₀ ≤ t →
          exposure τ v (shell (N := N) V v (j+d)) ≤
            ENNReal.ofReal (C * ((2 : ℝ)^t)^(-κ)) * capital τ v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
