module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Right
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Bound

/-! A single charge for the short ray, the amplified sector and the
lost terminal length. The sector receives an integrable majorant
before taking either of the two truncation limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Fee

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner

structure Control (S : Finset Sweep.Site → ℝ) (A B : ℝ) : Prop where
  nonneg : 0 ≤ B
  tail : A * Erase.tail S (A/4) ≤ B
  near : ∀ b ∈ Ioc (0:ℝ) (1/100), ∀ H > 0,
    2*A / √b * (stripGap S A + Force.F S A H (A/4)) +
      2 * (∫ l in Ioo (A*√b) (2*A), l * Erase.B S (l/2)) ≤ B / √b
  far : ∀ b ∈ Ioc (0:ℝ) (1/100), ∃ Y : ℝ → ℝ,
    (∀ r ∈ Icc (b*A) (4*A), ∀ H > 0, stripGap S r + Force.F S r H (r/4) ≤ Y r) ∧
      IntegrableOn Y (Ioo (b*A) (4*A)) ∧ (∫ r in Ioo (b*A) (4*A), Y r) ≤ B / √b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Fee
end
