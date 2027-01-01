module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.Depth

/-! Retain the two actual pointwise maps of the chosen linear system. A bound alone does not determine its invariant subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow Acceleration
open Slot (Mass)
open Eliminate (low)
open Acceleration.Bundle (Sheet)
variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r δ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} (S : Calibration.High.Supply κ Q Δ p d u η) {a : ℕ}
local notation "E" => Mass S.F u
local notation "L" => low Q Δ p
local notation "B" => S.F.ratio.val

def Reserved (w : Lag.Collar S.F u r δ a) (m n : ℕ) (C P D : ℝ) : Prop :=
  ∀ J : L →L[ℝ] E, (∀ x, S.m.Q (J x) = x) → ‖J‖ ≤ C →
    ∃ z : Data (Sheet Site E) (Sheet Site L), z.Bounds P (B^(a+n)) D d ∧
      z.J = Bundle.repeatAlong id J ∧ (∀ j, z.A j = Bundle.forward w S.m m n) ∧
      Sustains z (Bundle.flat Site E) (Bundle.flat Site L) ∧
      (∀ j, z.Q j = Bundle.repeatAlong id S.m.Q) ∧
      (∀ j, z.S j = Bundle.repeatAlong id S.m.S)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
