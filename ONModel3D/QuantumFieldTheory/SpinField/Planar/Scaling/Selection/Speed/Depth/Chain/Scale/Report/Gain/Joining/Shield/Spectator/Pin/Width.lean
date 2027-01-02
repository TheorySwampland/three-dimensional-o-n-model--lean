module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Acts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Certificate

/-! Changing the chart width keeps the same field, mesh, frame, polynomial
readings and stationary letter vector. The width of the private letters stays fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Network Network.Flow Critical NonGaussian
open Network.Eliminate (low)
open Network.Mobius.Table (Mesh)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ l d u σ c D H q : ℝ} [FiniteDimensional ℝ (low Q Δ l)]
    {η χ μ : Wide} {X : Calibration.High.Supply κ Q Δ l d u η}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {M : Mesh ν S p Q 1}
    {A : Type} [Fintype A] {U : A → Slot.Mass X.F u} {W : Reference.Reader A}
    {m : ℕ}

theorem Free.Certificate.atWidth (h : Free.Certificate hν M X D H q c) (hμ : μ.val ≤ 1/10) :
    Free.Certificate hν M (X.atWidth μ hμ) D H q c :=
  ⟨h.raw,h.probe,h.estimate,h.rate,h.tends⟩

theorem Pin.Acts.atWidth (h : Pin.Acts (m := m) X σ χ U W) (hμ : μ.val ≤ 1/10) :
    Pin.Acts (m := m) (X.atWidth μ hμ) σ χ U W :=
  ⟨⟨h.1.positive,h.1.margin,h.1.small,h.1.loss,h.1.admissible,h.1.dimension,h.1.law,
    h.1.regular,h.1.fixed,h.1.ordinary,h.1.registers⟩,h.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
