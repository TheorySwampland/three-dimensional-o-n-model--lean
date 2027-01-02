module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Physical.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Shift

/-! Read stationarity of the sampled letter law directly from the
observed child and its original translation rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch.Physical

open Critical MeasureTheory NonGaussian Reference Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {κ A X : Type} [Fintype κ] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m L L₀ n₀ B : ℕ} {d A₀ C b₀ ξ τ θ η : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {hν : IsFreeBoundaryState betaChi ν} {b : Book κ} [FiniteDimensional ℝ (low Q b.base d)]
    {e : OrthonormalBasis κ ℝ (low Q b.base d)} {R : Spacing}
    {ψ : RealTest} {g : Tag.Gain} {hc : Meet.Mixing.Interior K}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {hbase : ∀ i t, TreeJet.Baseline U i t} {z : ℕ × ℕ}
    {V : Sensor (A × Tag.Bits) 0 L} {W : Sensor (A × Tag.Bits) 0 (combine m L)}

theorem Sample.homogeneous
    (u : Sample (U := U) hν b e R B A₀ C b₀ n₀ L₀ ψ g ξ τ hc β q θ η hbase z V W) :
    Homogeneous (q z.1 (-(z.2:ℤ))) := by
  rw [← u.fine.draw]
  exact Chain.Scale.Report.Gain.Trace.stationary (P := V) hν u.repeated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch.Physical
end
