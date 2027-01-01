module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Result

/-! Preserve the precision and range of the physical interior test for estimates before passing to the quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Reference MeasureTheory NonGaussian Critical
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Letter.Packet.Field (Model)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ} {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Word A m)} {f : ℕ → Layers A}

namespace Exact

variable (hν : IsFreeBoundaryState betaChi ν)

def cutoff := min (min (Actual.Interior.prepare.{0} hν).choose (Actual.Sensor.bounds hν).choose)
  (Actual.Interior.price hν).choose

theorem cutoff_pos : 0 < cutoff hν :=
  lt_min (lt_min (Actual.Interior.prepare.{0} hν).choose_spec.1
    (Actual.Sensor.bounds hν).choose_spec.1) (Actual.Interior.price hν).choose_spec.1

def level := max (max (Actual.Interior.prepare.{0} hν).choose_spec.2.choose
  (Actual.Sensor.bounds hν).choose_spec.2.choose) (Actual.Interior.price hν).choose_spec.2.choose

end Exact

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Detector A X} {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}

def Profile.Certified (p : Profile V g w Z D hκ r f S χ) : Prop :=
  p.ε ≤ Exact.cutoff p.state ∧
  Actual.Geometry.Chosen p.ν V.interior p.ε κ (Exact.level p.state) g w Z p.W.N p.R S p.a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
