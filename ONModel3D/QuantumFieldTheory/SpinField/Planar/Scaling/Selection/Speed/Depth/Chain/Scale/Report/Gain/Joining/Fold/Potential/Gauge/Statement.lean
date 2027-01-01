module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Shift

/-! A translated difference of local primitives stays in the same class under a full-cell response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical


open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Taylor (table)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Actual.Update.Ring
open Real (exp)
local notation "Ω" => SpinConfiguration 2


def Gauge (ν : ProbabilityMeasure Ω) (η : ℝ) : Prop :=
  ∀ m d k : ℕ, 2 ≤ k → ∃ I ≥ (2:ℕ),
  ∀ δ > (0:ℝ), ∀ D > (0:ℝ), ∀ b > (0:ℝ), ∃ e > (0:ℝ), ∃ C > (0:ℝ),
  ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
    (hh : Homogeneous z) {H V : Layers A} (hs : Step ν hc q z η),
    Decays q I δ D H → Decays q I δ D V →
    ∀ U > (0:ℝ), Couple.Shifts hs.homogeneous I b U (summed q V) →
    Couple.Shifts hh k e (C*U) (summed z (increment hc hq d H V))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
