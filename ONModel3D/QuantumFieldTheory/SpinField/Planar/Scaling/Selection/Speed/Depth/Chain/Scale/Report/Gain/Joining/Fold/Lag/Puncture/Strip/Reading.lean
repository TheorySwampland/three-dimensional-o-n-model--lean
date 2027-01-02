module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Strip.Result

/-! The actual calibration supplies the shifted separation estimates for the whole common window. -/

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

variable [g.NeBot] {T : ℕ → ℕ}

variable (hb : Bound hν ε δ M)
    (hε : ε ≤ (Word.Collar.guard hν Current.bounded_twist).choose)
    (hv : ∀ d : ℕ, Word.Collar.Guarded ν ε V.interior g (actual w J) (fun s => layers Z (s+d)))
include hb hε hv

theorem terminal_strip (hl : l ≤ g) (hT' : ∀ᶠ s in l, T s ≤ actual w J s) :
    Word.Fold.Lag.Puncture.Strip.Estimates l T V.K (C.words J h.R) := by
  obtain ⟨C₀,hC₀,d,hd,hg⟩ := (Word.Collar.guard hν Current.bounded_twist).choose_spec.2
  refine Word.Fold.Lag.Puncture.Strip.result V.interior (hg ε hε) hC₀ hd ((hv 0).narrow hl hT')
    (fun _ _ => C.hh _) h.reads h.positive h.consistent (h.broad hl hT') ?_
  intro L hL a hp ho
  exact (h.ancestor hb (hL.trans hl) hp
    (ho.trans (Word.Track.subspan hT' hL))).narrow (hT'.filter_mono hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration.Reading
end
