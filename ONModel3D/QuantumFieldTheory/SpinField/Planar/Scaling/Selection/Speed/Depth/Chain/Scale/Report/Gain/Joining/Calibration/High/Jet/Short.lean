module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Jet.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Short

/-! Apply the ordinary detector to an actual selected short report, keeping its physical calibration. -/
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

variable
    (W₀ : Fields a (Δ+2*σ)) (hf : FieldPrint t W₀ D Y)
    (hd : 3 < d) (hg : Supply.Gap σ Q Δ d) (hσ : Δ+2*σ ≤ 3)
    (hj : 0 < j) (hB : X.F.ratio.val^j = (width m:ℝ)) (hk : 0 < k)
    {ρ : Group3 →* Equiv.Perm A} (hρ : v.U.letter = bits ρ)
    (hθ : θ.val ≤ 1/10)

open Letter.Packet.Sensor (Approaches step)
open Letter.Packet.Field (rebase)
open Letter.Packet.Field.Symmetry (Covariant)
open Reference (Reader)
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary (Stable)

variable {V₀ : A × Tag.Bits → Slot.Mass X.F u}
    {T : Reader (A × Tag.Bits)} {c : Spacing} {q₀ : ℝ}
    {G₀ : Initial.Layout X.F u q₀}
    (hr : Initial.Represents G₀ θ Δ V₀ (rebase Q c T))
    (hcov : Letter.Packet.Field.Symmetry.Covariant (bits ρ) (rebase Q c T))
    (hT : ∃ L₀, v.W = rebase Q c L₀ ∧ Letter.Packet.Sensor.Approaches (Q.map fun ω => c.val • ω)
      (fun j => (Letter.Packet.Sensor.step Δ v.K)^[j] T) L₀)
    (hs : Δ+4*σ < 3/2) (hl : Placement.loss X.F θ.val ≤ σ)
    (hμ : 0 < θ.val)


open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)

variable {ν : Collision.State} {S₀ : LatticeFamily} {g₀ : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (hf₀ : g₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ g₀) (hΔ : Δ < 1)
    (he : Outer v) (hi : Inner v) (w : Letter.Period.Neutral s)
    (ht : 0 < Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.entry v.system v.W 0 0)
    (hseed : W₀.seed = Speed.Depth.Radial.Magnetic.Word.Seed.physical v hρ ht)
    (hcub : W₀.seed.Cubic) (c₁ : ℝ)
    {b₁ : ℕ} (hperiod : X.F.period = (3:ℝ)^b₁) (hroom : 1/3 < u)

include J hμ hf hd hσ hj hB hk hr hcov hT hs hl hν hS hf₀ hQ hΔ he hi w ht hseed hcub hperiod hroom

set_option maxHeartbeats 3200000 in
theorem FieldPrint.short {ω : Wide} (hpay : Real.log t.gain.a ≤ θ.val - ω.val)
    {r₀ : ℝ} (hu : Bare.Rooted.Stable.ShortBranch X
      (Recovery.Local.Start.initial (X.atWidth θ hθ).h X.c c₁ Δ)
      ((X.atWidth θ hθ).replacement hg sp k) ρ
      (Initial.Orbit.project (bits ρ) V₀) θ r₀ v.K) :
    Recovery.Full.Registered a t.result.table Y ω := by
  obtain ⟨Θ,inst,S,hη,hm,_,hclear,ho,hrow,U,hU,_,hst⟩ := hu
  subst θ
  exact FieldPrint.tested t J W₀ hf hd hg hσ hj hB hk hρ S le_rfl hθ ho hm hclear hrow hU
    (by linarith only [hroom]) hr hcov hT hs hl hμ hν hS hf₀ hQ hΔ he hi w ht hseed hcub c₁
    hst hperiod hroom hpay

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
