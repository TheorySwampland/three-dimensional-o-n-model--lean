module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Local.Uniform

/-! Supply the stationary target on the physical locus from the same uniformly screened laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration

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
    (C : Calibration hν ε δ M st g w Z hκ r f)

set_option maxHeartbeats 650000
set_option maxRecDepth 4096

open scoped Topology
open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Joining.Passage (Parameters)
open Chain.Scale.Report.Gain.Joining.History (Stage)
open Chain.Scale.Report.Gain.Carrier.Balance.Phase (schedule)
open Chain.Scale.Report.Gain.Carrier.Balance (Book Track)
open Chain.Scale.Report.Gain.Joining.Passage.Cover (Canonical)
open Chain.Scale.Report.Gain.Joining.Passage.Prediction (uniform_local)

variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {o : Parameters} {J₀ : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {t : Track A r J₀ b G}
    {s : List (Stage (Word A m × U))}
    {H : Type*} [NormedAddCommGroup H] {φ : Modes V → H}
    {sensor : Modes V → Reader A} {src : Modes V → Source}
    {p : Modes V → Reference.Table A}
    {Φ : Family V.K st.coordinates.detector φ sensor src p}

include C in
theorem stationary_screen_local
    (hexp : ∀ᶠ i in (𝓝[{x | φ x = 0}] (0 : Modes V)), o.LocalRealizes ν V.U.letter V.K t s (Φ.letter i))
    (hca : Canonical A r J₀ s) :
    ∃ a > (0:ℝ), ∃ E > (0:ℝ), ∃ L > (0:ℝ),
    ∀ᶠ i in (𝓝[{x | φ x = 0}] (0 : Modes V)),
      Chain.Scale.Report.Gain.Trace.Strict (Φ.letter i) ∧
      Chain.Scale.Report.Gain.Trace.Shielded r (Φ.letter i) a E ∧
      Chain.Scale.Report.Gain.Joining.Passage.Annular (Φ.letter i) (o.d/2) L :=
  uniform_local V.interior (C.data (schedule 0)).kernel C.positive hκ C.axis.lower hca hexp

variable {x : ℕ → Modes V} {T : ℕ → ℕ}

include C in
theorem stationary_target_local
    (hexp : ∀ᶠ i in (𝓝[{x | φ x = 0}] (0 : Modes V)), o.LocalRealizes ν V.U.letter V.K t s (Φ.letter i))
    (hca : Canonical A r J₀ s) (hx : Tendsto x g (𝓝 0))
    (hx₀ : ∀ i, ‖x i‖ ≤ Φ.radius ∧ φ (x i) = 0) (hl : l ≤ g) :
    Word.Trace.Target l T V.K (fun i _ => Φ.letter (x i)) := by
  have h₀ : Tendsto x g (𝓝[{x | φ x = 0}] (0 : Modes V)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx,.of_forall fun i => (hx₀ i).2⟩
  have hp i := (Φ.realizes (x i) (hx₀ i).1 (hx₀ i).2).letter
  obtain ⟨a,ha,E,hE,_,_,hs⟩ := C.stationary_screen_local hexp hca
  refine ⟨fun i _ => Meet.Reading.positive (C.axis.lower _ (hp i).fixed) hκ,
    fun _ _ _ _ => .of_forall fun i _ _ => (hp i).fixed,?_⟩
  intro j hj _
  exact Chain.Scale.Report.Gain.Joining.Passage.Prediction.screened (q := fun i => Φ.letter (x i)) V.interior
    (C.data (schedule 0)).kernel ha hE.le
    (((h₀.eventually hs).filter_mono hl).mono fun _ hi => ⟨hi.1,hi.2.1⟩) hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration
end
