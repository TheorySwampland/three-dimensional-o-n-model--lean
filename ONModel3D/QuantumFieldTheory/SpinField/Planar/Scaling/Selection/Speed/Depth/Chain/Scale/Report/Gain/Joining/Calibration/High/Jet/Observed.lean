module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Jet.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Width

/-! Attach the actual projected alphabet to each order of the same stationary chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Acceleration.Start.Local (Coefficients PeriodReadout)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Critical
open scoped Classical Topology

namespace Bare.Rooted

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Packet.Field.Low (Setup)
open MvPowerSeries

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {v : Letter.Packet.Field.Model Q Δ m (A × Planar.Recovery.Letter.Tag.Bits)} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (W : Fields a α)


open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic.Recovery (exteriorRead)

variable {M n j k : ℕ} {σ : ℝ}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ}
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone}

open Planar.Recovery.Letter
open Planar.Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Period.Magnetic.Recovery (Values Agreement observed)

variable {Θ : Type} [Fintype Θ]
    (W₀ : Fields a (Δ+2*σ)) (hf : FieldPrint t W₀ D Y)
    (hd : 3 < d) (hg : Supply.Gap σ Q Δ d) (hσ : Δ+2*σ ≤ 3)
    (hj : 0 < j) (hB : X.F.ratio.val^j = (width m:ℝ)) (hk : 0 < k)
    {ρ : Group3 →* Equiv.Perm A} (hρ : v.U.letter = bits ρ)
    (S : Letter.Period.Magnetic.Report.Step X.F u Δ σ m (A × Tag.Bits) Θ)
    (hw : μ.val ≤ S.η.val) (hθ : S.η.val ≤ 1/10)
    (ho : S.op = (X.atWidth S.η hθ).replacement hg sp k)
    (hm : S.mark = Tag.mark) (hclear : 1 < S.clearance)
    (hrow : S.weights.Realizes v.K S.mark S.r)

local notation "ζ" => X.F.widen μ.val S.η.val ∘ (J.move ∘ x)

include hf hd hσ hj hB hk hρ hw ho hm hclear hrow

theorem FieldChart.observed (hc : FieldChart t J W₀ D Y M μ x)
    (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) :
    Letter.Period.Magnetic.Recovery.Full.Step.Control S v.K (bits ρ) hn ψ X.o ζ := by
  rw [← hρ]
  refine FieldChart.control t J W₀ hf hc hd.le hg hσ hw hθ hk hj hB hn ψ S rfl ho hclear hrow ?_
  intro V hv
  rw [hρ] at hv
  rw [hm,← Initial.Orbit.colors_project ρ,hv]

theorem FieldChart.ordinary_step (hc : FieldChart t J W₀ D Y M μ x)
    (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (V : A × Tag.Bits → Slot.Mass X.F u)
    (hv : Recovery.Full.Step.normalized (bits ρ) S.η V)
    (O : Flow.Family) (hO : Recovery.Exterior X.F u O) (i : A × Tag.Bits) :
    Slot.pairing S.protect S.region.small S.η O X.o (X.F.slice X.o S.η.width)
        (S.action (Initial.Orbit.project (bits ρ)) S.op.base V i) =
      Slot.pairing S.protect S.region.small S.η O X.o (X.F.slice X.o S.η.width)
        (Recovery.Full.update S v.K V i) :=
  (FieldChart.observed t J W₀ hf hd hg hσ hj hB hk hρ S hw hθ ho hm hclear hrow hc hn ψ).real_step
    a.experiment.zero V hv O hO i

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
