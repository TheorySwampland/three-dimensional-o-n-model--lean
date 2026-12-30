module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Density

/-! The positive cone of real readings is closed in the norm of the field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Critical Filter MeasureTheory
open scoped Topology

variable {Q : FieldLaw 2} {c Δ : ℝ}

/-- Closure of the readings of nonnegative tests. -/
def Positive (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (X : Lp ℝ 2 Q.toMeasure) : Prop :=
  ∃ f : ℕ → RealTest, (∀ n x, 0 ≤ f n x) ∧
    Tendsto (fun n => reading hu (f n)) atTop (𝓝 X)

theorem positive_reading (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    {f : RealTest} (hf : ∀ x, 0 ≤ f x) : Positive hu (reading hu f) :=
  ⟨fun _ => f,fun _ => hf,tendsto_const_nhds⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
end
