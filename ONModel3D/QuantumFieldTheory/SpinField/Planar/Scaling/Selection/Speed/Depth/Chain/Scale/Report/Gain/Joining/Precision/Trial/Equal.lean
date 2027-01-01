module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Calibrated

/-! Calculate the complete microscopic witness from the original normalized reader and the stationary branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open scoped Topology Classical
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Precision.Count (Connected)
open Acceleration.Euclidean (Trajectory Reading tilt)
open Acceleration.Menu (Column Signal)

namespace Bare.Rooted

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X₀ : Supply κ Q Δ p d u η)
    {M a m n ℓ : ℕ} {H δ C P D σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw (Slot.scale X₀.F ℓ).val m j i b k C T)
    (g : Cluster.Scheme X₀.F u (Slot.scale X₀.F ℓ).val H δ m a)

local notation "r" => Subtype.val (Slot.scale X₀.F ℓ)
local notation "L₀" => low Q Δ p
local notation "E₀" => Space X₀.F (r/2) r {0}
local notation "B" => X₀.F.ratio.val

open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

open Translation (Tilt)
open Chart.Child (Pass clearance word)
open Letter.Period.Magnetic.Initial.Place (Invariant Substitute)
open Letter.Period.Magnetic.Report (Step colors vacuum)
open Letter.Period.Magnetic.Recovery
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable [MeasurableSpace A] {V : Finset Site} {Z : Tilt (Word A m)} {τ : ℝ}
    {Θ : Type} [Fintype Θ] (S : Step X₀.F u Δ σ m A Θ)
    {K : Reference.Channel (width m) A} (hc : Meet.Mixing.Interior K)

open Equator.Rigid (normalizedLaw normalizedKernel)
open Letter.Packet.Field (rebase)
open Letter.Packet.Sensor (Approaches step)
open Letter.Packet.Field.Symmetry (Covariant)
open Letter.Period.Magnetic.Initial
open Recovery.Letter.Restart.Symmetry (Group3)
open Translation.Placement (install)
open Experiment.Reading (groupedReader)
open Critical (Spacing)
variable [Nonempty A] [MeasurableSingletonClass A]
    {ρ : Group3 →* Equiv.Perm A} {Y : A → Slot.Mass X₀.F u}
    {U : Table.Map X₀.F.Tone → A → Slot.Mass X₀.F u}
    {W L : Reference.Reader A} {c : Spacing} {q : ℝ} {g₀ : Layout X₀.F u q}
    {res : Spherical.Atlas.Resolution} {d₀ : Spacing} {I : Site → Fin (res.count n)}
    {p₁ : Translation.Placement.Outer (normalizedLaw Q) (groupedReader W Δ m) n M Z.zone}

include z in
theorem actual_witness (sp : Flow.Spectrum Q Δ) (hm : 0 < m) (hv : r/2 < 1/2)
    (ht : S.η = θ) (hk : S.weights.Realizes K S.mark S.r)
    (hi : Invariant X₀.F (Flow.value X₀.F.cost X₀.F.period_pos X₀.o θ.width))
    (ha : Visit.Advances S θ S.protect S.region.small X₀.o K (Orbit.project ρ))
    (hX : S.Branch (Orbit.project ρ) (Orbit.project ρ Y) U)
    (hw' : Letter.Period.Magnetic.Initial.Admissible X₀.F θ Δ)
    (hr : Represents g₀ θ Δ Y (rebase Q c L)) (hcov : Letter.Packet.Field.Symmetry.Covariant ρ (rebase Q c L))
    (hT : ∃ P, W = rebase Q c P ∧
      Approaches (Q.map fun ω => c.val • ω) (fun j => (step Δ K)^[j] L) P)
    (ho : Probe.Ordinary θ X₀.o (normalizedKernel Q) Δ)
    (h₀ : Experiment.Exchange.Locations res d₀ Δ I p₁)
    (he : Z.base = (install p₁).draw (normalizedLaw Q)) (τ : ℝ)
    (hW : s.input b = U S.op.base)
    (hz : Mark.Orbit.project (colors s.mark (s.input b)) = colors s.mark (s.input b))
    (hb : Substitute h X₀.o s.R)
    (hgap : ∀ d, clearance X₀.F r m j i (X₀.F.ends.inner d))
    (hs : r/(width m:ℝ)*B^k = (Slot.scale X₀.F i).val) (hpos : k ≠ 0) :
    ∃ O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) => E₀) ℝ,
      Witness (s := s) (h := h) (j := j) (i := i) (b := b) (k := k)
        X₀ (Meet.Terminal.rule hc 0) (word ℓ S.grading S.region.small S.protect θ (s.input b)) O
        (fun a => Shrink.push ℓ S.region.small S.protect θ (s.input b a)) Z τ := by
  obtain ⟨hY,he',O,hO,hx⟩ := Visit.rows ht sp.system hc hk hi ha hX hw' hr hcov hT
    hm hv ho h₀ he τ hW
  exact ⟨O,measured X₀ z S hc O hv ht hk hi hY he' hz hb hgap hs hpos hO hx⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
