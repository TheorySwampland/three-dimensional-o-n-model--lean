module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.FieldStamp

/-! Identify the real four operations on the marked chain at the
physical base and at every admissible change of width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Critical Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Calibration.High.Interpret (Stamp Realizes)
open Network.Flow.Joint.Change (exterior)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short.Free (Fields)
open Equator.Rigid (normalizedKernel)
open scoped Classical Topology Ring

namespace Bare.Rooted

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η : Wide}
    (X : Supply κ Q Δ p d u η) {m r : ℕ}
    {v : Letter.Packet.Field.Model Q Δ m A} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (W : Fields a α) {b : Mark.Book κ}

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1150000
set_option maxRecDepth 4096

theorem field_state (he : X.F.ends = b.ends) :
    let t := fieldStamp X W he
    t.b = b ∧ t.D = X.m.D.toLinearMap ∧
    t.L = W.read 0 (UniqueCFT.Rigidity.Arc.QuotientRing.residue a.drift 0 a.experiment.zero) ∧
    Realizes X.h X.c X.m.a t.state t.chain (X.gram X.base)⁻¹ʳ (exterior X.F X.h X.o X.base) := by
  intro t
  exact ⟨rfl,rfl,rfl,X.realizes.self_of_nhds t⟩

theorem all_widths (he : X.F.ends = b.ends) (μ : Wide) (hμ : μ.val ≤ 1/10) :
    let Z := X.atWidth μ hμ
    let t := fieldStamp Z W he
    t.b = b ∧ t.D = X.m.D.toLinearMap ∧ t.L = (fieldStamp X W he).L ∧
    Realizes Z.h Z.c Z.m.a t.state t.chain (Z.gram Z.base)⁻¹ʳ (exterior Z.F Z.h Z.o Z.base) :=
  field_state (X.atWidth μ hμ) W he

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
