module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Columns

/-! Recover the stationary bases from the same sampled field and letter laws used in the signed comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field (Model)
open Recovery.Letter
open Carrier.Tier (Route)
open Radial.Magnetic.Actual.Bridge (Calibration)
open Chain.Scale.Cap.Physical (Stationary)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState NonGaussian.betaChi ν}
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)]
    [BorelSpace (A × Tag.Bits)] {v : Model Q Δ m (A × Tag.Bits)}
    {z : Stationary v} {I : Type} {l : Filter I} {P : I → FieldLaw 2} {d₁ : I → ℝ}
    {q₁ : I → Letters (A × Tag.Bits)} {U : Reader (A × Tag.Bits)}
    {F : I → Reference.Source} {T : I → Reference.Table (A × Tag.Bits)}
    {ε η κ : ℝ} {hκ : 0 < κ} {M : ℕ} {g : Filter ℕ}
    {w : ℕ → ℝ} {y : ℕ → Letters (A × Tag.Bits)}
    {r : Route (A × Tag.Bits) (Word (A × Tag.Bits) m)}
    {g₀ : ℕ → ∀ j, Word (A × Tag.Bits) j → ℝ}

set_option maxHeartbeats 1800000 in
theorem Columns.bases (h : Columns l Q Δ v U P d₁ q₁ F T)
    (C : Calibration hν ε η M z g w y hκ r g₀) (ht : Turns v.U.letter U) :
    ∀ᶠ i in l, Spectrum.Base v.U.letter v.K (q₁ i) := by
  obtain ⟨_,_,_,hP,_⟩ := h.physical
  filter_upwards [h.real,hP,h.signed] with i hr hp ho
  exact C.stationary_base ht hr hp ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart
end
