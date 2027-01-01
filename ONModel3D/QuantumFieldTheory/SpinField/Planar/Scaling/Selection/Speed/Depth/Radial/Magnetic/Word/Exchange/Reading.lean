module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Shifted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Production
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Close

/-! Derive the coefficients, forward transport, spatial translations and internal rotations from one calibrated reading on the wider window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Asymptotics MeasureTheory NonGaussian Critical Reference
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route Respects)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Bridge (Calibration)
open scoped Classical Chain.Scale.Nearby

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ} {st : Stationary V}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ}
    {l : Filter ℕ} {w J J' : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Actual.Update.Layers A}
    {C : Calibration hν ε δ M st l w Z hκ r f}
    [FiniteDimensional ℝ (Modes V)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes V → H} {sensor : Modes V → Reader A} {src : Modes V → Source}
    {c : Letter.Pattern A → ℝ} {Y₀ : (Fin st.rank → ℝ) → Chain.Scale.Nearby.TableSpace A}
    {n : ℕ} {Φ : Family V.K st.coordinates.detector φ sensor src
      (Magnetic.Trace.table st.setup.orthonormalBasis.toBasis c Y₀)}
    {hT : Magnetic.Trace.TableData st.coordinates.drift (MvPowerSeries.subst st.coordinates.inverse ∘
      Letter.Center.Test.words V.estimates st.setup.dynamics.Q) c Y₀}
    (a : C.Reading J n Φ hT)
local notation "N" => actual w J'
local notation "T" => actual w J

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6144 in
theorem inputs [l.NeBot] (hb : Calibration.Bound hν ε δ M)
    (hε : ε ≤ (Collar.guard hν Current.bounded_twist).choose)
    (hv : ∀ d : ℕ, Collar.Guarded ν ε V.interior l T (fun s => layers Z (s+d)))
    (hJ : Common l w J') (ht : ∀ᶠ s in l, N s ≤ T s) (hn : Trace.Narrow l N T) :
    Inputs l N V.K V.U.letter (layers Z) (C.words J a.R) := by
  have htop := (Residue.Depth.room_limit C.axis.speed
    (Contact.room C.axis.speed hJ.nonneg hJ.room)).2
  have hsrc := a.source hb hε hv le_rfl
  refine ⟨a.production hb hε hv le_rfl ht hn,a.internal htop ht,Actual.Physical.respects V,
    TreeJet.baseline a.approach a.response,
    TreeJet.consistent (Actual.Test.tests A) (C.base J) a.R,a.profile_base,
    (Actual.Test.tests A).cylinders.word_bound a.approach.bound a.response.growth,
    forward hn hsrc.forward,shifted hn
      (Actual.Lattice.compatible (Actual.Test.tests A) (C.base J) a.R) ?_⟩
  intro L hl j hj hj'
  exact a.close hb hl (Probe.positive hj) (Probe.short hj hj'.short)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
