module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Frequency
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Leg

/-! Use the controlled real step and the actual measured high-width table to compute the frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot
open Eliminate (low)
open Letter.Period.Magnetic
variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} (X : Supply κ Q Δ p d u η)
    (hd : 3 ≤ d) (h : Gap σ Q Δ d) (ht : Δ+2*σ ≤ 3)
open Initial
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd (Full)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Return.Local

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A} {f : Setup v r}
    {a : StationaryCoordinates v.K f.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates f.dynamics.Q) v.q f.dynamics.F}
    (W : Short.Free.Fields a (Δ+2*σ))
    (s : Spectrum Q Δ) {b : Mark.Book κ} {l n k B : ℕ} {q : ℝ}


open Precision
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Sensor (Approaches step)
open Letter.Packet.Field (rebase)
open Letter.Packet.Field.Symmetry (Covariant)
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open MvPowerSeries
variable {Θ : Type} [Fintype Θ] {S : Report.Step X.F u Δ σ m A Θ}
    {ρ : Group3 →* Equiv.Perm A} {Y : A → Mass X.F u}
    {U : Table.Map X.F.Tone → A → Mass X.F u}
    {T : Reference.Reader A} {c : Spacing} {g : Initial.Layout X.F u q}
    {M : ℕ} {hn : n ≤ M} {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {y : (Fin r → ℝ) → Table.Map X.F.Tone}

include hd W s in
theorem measured_frequency (he : X.F.ends = b.ends)
    (hσ : 0 < σ) (hs : Δ+4*σ < 3/2) (hl : Placement.loss X.F η.val ≤ σ)
    (hp : 0 < u) (hη : S.η = η)
    (hc : Recovery.Full.Step.Control S v.K ρ hn ψ X.o y)
    (hX : S.Branch (Orbit.project ρ) (Orbit.project ρ Y) U)
    (hr : Represents g η Δ Y (rebase Q c T)) (hcov : Covariant ρ (rebase Q c T))
    (hT : ∃ L, v.W = rebase Q c L ∧ Approaches (Q.map fun ω => c.val • ω)
      (fun j => (step Δ v.K)^[j] T) L) (t : Letter.Pattern A) :
    Cylinder.observation S.protect hp S.region.small S.η X.o U t (X.F.slice X.o S.η.width) =
      Letter.frequency v.q t := by
  have hm := W.similarity 0 _ (W.ordinary 0)
  have ht₀ := X.printed hd he (W.physical 0) hm
  have hi := X.invariant hd hm ht₀
  have ho := Probe.ordinary η X.o X.valid.fit (W.physical 0) ht₀ (X.unmarked hd)
  have hw : Initial.Admissible X.F η Δ :=
    ⟨Δ,σ,hl,by linarith only [s.positive,hσ],by linarith only [hs,hσ],
      by simpa only [sub_self,abs_zero] using hσ.le⟩
  have ha := Visit.controlled hη hc a.experiment.zero
  have hb := hc.exact_base
  rw [hη] at hb ⊢
  exact (Visit.frequency hη s.system v.interior hc.realizes hi ha hX hw hr hcov hT
    hp hb ho t).trans (congrArg (fun q => Letter.frequency q t) v.actual.draw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
