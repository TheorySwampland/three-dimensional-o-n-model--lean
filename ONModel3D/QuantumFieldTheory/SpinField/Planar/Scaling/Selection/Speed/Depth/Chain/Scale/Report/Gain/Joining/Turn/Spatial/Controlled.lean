module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Controlled
import Mathlib.Tactic.Linarith

/-! Use the real jet data on the full box. Record the specific physical observation as well as the witness equations used for the printed menu. -/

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

open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period (StationaryCoordinates)
open Letter.Packet.Field.Low (Setup)
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
variable {r₁ n₁ N₁ l₁ k₁ : ℕ} {v : Letter.Packet.Field.Model Q Δ m A} {f : Setup v r₁}
    {α : StationaryCoordinates v.K f.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates f.dynamics.Q) v.q f.dynamics.F}
    (B₁ : Fields α (Δ+2*σ)) {book : Mark.Book κ}
    {p₁ : Translation.Placement.Outer (normalizedLaw Q) (groupedReader v.W Δ m) n M Z.zone}
    {hn₁ : n₁ ≤ N₁} {ψ : QuotientRing (Fin r₁) α.drift N₁ →ₐ[ℝ] RealJet n₁}
    {y : (Fin r₁ → ℝ) → Table.Map X₀.F.Tone}

include z B₁ in
theorem direct_witness (sp : Flow.Spectrum Q Δ) (hd : 3 ≤ d)
    (hg : Supply.Gap σ Q Δ d) (hs : Δ+4*σ < 3/2) (hl : Letter.Period.Magnetic.Placement.loss X₀.F θ.val ≤ σ)
    (hb : X₀.F.ends = book.ends) (hi : Mark.Orbit.Invariant book ℝ)
    (hr₀ : 0 < l₁) (hr₁ : B^l₁ = (width m:ℝ)) (hk₁ : 0 < k₁)
    (hR : s.R = (X₀.atWidth θ h.width).replacement hg sp k₁)
    (ht : S.η = θ) (hm : S.mark = s.mark)
    (hc₀ : Full.Step.Control S v.K ρ hn₁ ψ X₀.o y)
    (hX : S.Branch (Orbit.project ρ) (Orbit.project ρ Y) U)
    (hr : Represents g₀ θ Δ Y (rebase Q c L)) (hcov : Letter.Packet.Field.Symmetry.Covariant ρ (rebase Q c L))
    (hT : ∃ P, v.W = rebase Q c P ∧
      Approaches (Q.map fun ω => c.val • ω) (fun j => (step Δ v.K)^[j] L) P)
    (hz₀ : Z.zone ⊆ box M)
    (he : Z.base = (install p₁).draw (normalizedLaw Q)) (τ : ℝ)
    (hW : s.input b = U S.op.base)
    (hv : r/2 < 1/2)
    (hgap : ∀ d, clearance X₀.F r m j i (X₀.F.ends.inner d))
    (hscale : r/(width m:ℝ)*B^k = (Slot.scale X₀.F i).val) (hpos : k ≠ 0) :
    ∃ O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) => E₀) ℝ,
      Probe.Direct θ S.protect X₀.o ℓ hv M O ∧
      Witness (s := s) (h := h) (j := j) (i := i) (b := b) (k := k)
        X₀ (Meet.Terminal.rule v.interior 0) (word ℓ S.grading S.region.small S.protect θ (s.input b)) O
        (fun a => Shrink.push ℓ S.region.small S.protect θ (s.input b a)) Z τ := by
  let A₀ := X₀.atWidth θ h.width
  have hp := B₁.similarity 0 _ (B₁.ordinary 0)
  have hz := A₀.printed hd hb (B₁.physical 0) hp
  have ho := Probe.ordinary θ A₀.o A₀.valid.fit (B₁.physical 0) hz (A₀.unmarked hd)
  have hσ := s.positive
  have hw' : Letter.Period.Magnetic.Initial.Admissible X₀.F θ Δ :=
    ⟨Δ,σ,hl,by linarith only [sp.positive,hσ],by linarith only [hs,hσ],
      by simpa only [sub_self,abs_zero] using hσ.le⟩
  obtain ⟨hi₀,hsub⟩ := A₀.measured_legs hd hg (by linarith only [hs,hσ]) B₁ sp hb hi
    hr₀ (hr₁.trans (pow_one _).symm) hk₁
  have hdim : 0 < m := by have h₂ := v.dimension; unfold width at h₂; omega
  have hmarks : Mark.Orbit.project (colors s.mark (s.input b)) = colors s.mark (s.input b) := by
    rw [← hm,hW]
    exact hc₀.marks _ (Calibration.Stationary.total hX).self_of_nhds.2
  have hleg : Substitute h X₀.o s.R := by
    rw [hR]
    exact hsub
  obtain ⟨hY,he',O,hD,hO,hx⟩ :=
    Visit.direct_rows ht sp.system v.interior hc₀.realizes hi₀
      (Visit.controlled ht hc₀ α.experiment.zero) hX hw' hr hcov hT hdim hv ho hz₀ he τ hW
  exact ⟨O,hD,measured X₀ z S v.interior O hv ht hc₀.realizes hi₀ hY he' hmarks hleg
    hgap hscale hpos hO hx⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
