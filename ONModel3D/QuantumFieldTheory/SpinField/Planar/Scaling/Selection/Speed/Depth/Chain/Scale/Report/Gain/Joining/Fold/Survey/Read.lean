module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Updates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Baseline
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Cylinder

/-! The readings on both sides of the moving window use the same zero-degree law and all refinements of that law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration.Reading

open Filter Asymptotics Reference MeasureTheory NonGaussian Critical
open Recovery.Letter (Word)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Update (Layers)
open Meet (PositiveScale window)
open Meet.Weight (actual)
open scoped Classical Chain.Scale.Nearby

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ} {st : Stationary V}
    {g l : Filter ℕ} {w J a : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Word A m)} {f : ℕ → Layers A}
    {C : Calibration hν ε δ M st g w Z hκ r f}

set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable [FiniteDimensional ℝ (Modes V)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes V → H} {sensor : Modes V → Reader A} {src : Modes V → Source}
    {c : Letter.Pattern A → ℝ} {Y₀ : (Fin st.rank → ℝ) → Chain.Scale.Nearby.TableSpace A}
    {n : ℕ} {Φ : Family V.K st.coordinates.detector φ sensor src
      (Trace.table st.setup.orthonormalBasis.toBasis c Y₀)}
    {hT : Trace.TableData st.coordinates.drift (MvPowerSeries.subst st.coordinates.inverse ∘
      Letter.Center.Test.words V.estimates st.setup.dynamics.Q) c Y₀}
    (h : C.Reading J n Φ hT)


include h in
theorem positive (s : ℕ) (i : ℤ) (S : Finset Site) (y : ↥S → A) :
    0 < entries (layers Z s i) S y :=
  Meet.Reading.positive (h.h.source.floor s i) h.h.lower S y

theorem reads (s : ℕ) (i : ℤ) (S : Finset Site) :
    Word.Probe.Reads (entries (layers Z s i) S) (C.words J h.R) s i :=
  fun f => congrFun (Word.Survey.baseline_test (B := Test.tests A) (z := layers Z) h.approach h.response s i S) f

theorem consistent : Word.Latent.Consistent (C.words J h.R) :=
  Word.Latent.consistent (Test.tests A) (C.base J) h.R

variable {T : ℕ → ℕ}

theorem independence (hε : ε ≤ (Word.Collar.guard hν Current.bounded_twist).choose)
    (hv : ∀ d : ℕ, Word.Collar.Guarded ν ε V.interior g (actual w J) (fun s => layers Z (s+d)))
    (hl : l ≤ g) (hT' : ∀ᶠ s in l, T s ≤ actual w J s) :
    Word.Survey.Independence l T V.K (C.words J h.R) := by
  obtain ⟨C₀,hC₀,d,hd,hg⟩ := (Word.Collar.guard hν Current.bounded_twist).choose_spec.2
  exact Word.Collar.independence V.interior (hg ε hε) hC₀ hd ((hv 0).narrow hl hT')
    (fun _ _ => C.hh _) h.reads

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration.Reading
end
