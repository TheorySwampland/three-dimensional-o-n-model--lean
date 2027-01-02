module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Controlled
import Mathlib.Tactic.Linarith

/-! Obtain the exterior trial from the actual controlled stationary branch on the same high template and fitted book. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Precision
open Precision.Seed
open Precision.Seed.Bare.Rooted
open Filter Network Network.Flow Acceleration
open scoped Topology Classical
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Precision.Count (Connected)
open Acceleration.Euclidean (Trajectory Reading tilt)
open Acceleration.Menu (Column Signal)


variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X₀ : Supply κ Q Δ p d u η)
    {M a m n ℓ : ℕ} {H δ C P D σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
local notation "B" => X₀.F.ratio.val

open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

open Translation (Tilt)
open Chart.Child (Pass clearance word)
open Letter.Period.Magnetic.Initial.Place (Invariant Substitute)
open Letter.Period.Magnetic.Report (Step colors vacuum)
open Letter.Period.Magnetic.Recovery
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable [MeasurableSpace A]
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
    {hn₁ : n₁ ≤ N₁} {ψ : QuotientRing (Fin r₁) α.drift N₁ →ₐ[ℝ] RealJet n₁}
    {y : (Fin r₁ → ℝ) → Table.Map X₀.F.Tone}


structure Acts (σ : ℝ) (θ : Wide) (Y : A → Slot.Mass X₀.F u) (W : Reference.Reader A) : Prop where
  positive : 0 < Δ
  margin : 0 < σ
  small : 2 * (Δ + 2*σ) < 3
  loss : Letter.Period.Magnetic.Placement.loss X₀.F θ.val ≤ σ
  admissible : Letter.Period.Magnetic.Initial.Admissible X₀.F θ Δ
  dimension : 0 < m
  law : Stress.ConformalLaw (normalizedLaw Q) Δ
  regular : FirstZero.RegularLaw (normalizedLaw Q)
  fixed : Invariant X₀.F (Flow.value X₀.F.cost X₀.F.period_pos X₀.o θ.width)
  ordinary : Probe.Ordinary θ X₀.o (normalizedKernel Q) Δ
  registers : Registers Δ θ X₀.valid.fit.one X₀.h.upper X₀.o (normalizedLaw Q)
    (normalizedKernel Q) Y W

include B₁ in
theorem acts (sp : Flow.Spectrum Q Δ) (hd : 3 ≤ d)
    (hg : Supply.Gap σ Q Δ d) (hs : Δ+4*σ < 3/2) (hl : Letter.Period.Magnetic.Placement.loss X₀.F θ.val ≤ σ)
    (hb : X₀.F.ends = book.ends) (hi : Mark.Orbit.Invariant book ℝ)
    (hr₀ : 0 < l₁) (hr₁ : B^l₁ = (width m:ℝ)) (hk₁ : 0 < k₁)
    (hσ : 0 < σ) (hw : θ.val ≤ 1/10)
    (ht : S.η = θ)
    (hc₀ : Full.Step.Control S v.K ρ hn₁ ψ X₀.o y)
    (hX : S.Branch (Orbit.project ρ) (Orbit.project ρ Y) U)
    (hr : Represents g₀ θ Δ Y (rebase Q c L)) (hcov : Letter.Packet.Field.Symmetry.Covariant ρ (rebase Q c L))
    (hT : ∃ P, v.W = rebase Q c P ∧
      Approaches (Q.map fun ω => c.val • ω) (fun j => (step Δ v.K)^[j] L) P)
    : Acts (m := m) X₀ σ θ (U S.op.base) v.W := by
  let A₀ := X₀.atWidth θ hw
  have hp := B₁.similarity 0 _ (B₁.ordinary 0)
  have hz := A₀.printed hd hb (B₁.physical 0) hp
  have ho := Probe.ordinary θ A₀.o A₀.valid.fit (B₁.physical 0) hz (A₀.unmarked hd)
  have hw' : Letter.Period.Magnetic.Initial.Admissible X₀.F θ Δ :=
    ⟨Δ,σ,hl,by linarith only [sp.positive,hσ],by linarith only [hs,hσ],
      by simpa only [sub_self,abs_zero] using hσ.le⟩
  obtain ⟨hi₀,hsub⟩ := A₀.measured_legs hd hg (by linarith only [hs,hσ]) B₁ sp hb hi
    hr₀ (hr₁.trans (pow_one _).symm) hk₁
  have hdim : 0 < m := by have h₂ := v.dimension; unfold width at h₂; omega
  exact ⟨sp.positive,hσ,by linarith only [hs,hσ],hl,hw',hdim,sp.system.normalized,
    sp.system.regular,hi₀,ho,observe ht sp.system v.interior hc₀.realizes hi₀
      (Visit.controlled ht hc₀ α.experiment.zero) hX hw' hr hcov hT⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
