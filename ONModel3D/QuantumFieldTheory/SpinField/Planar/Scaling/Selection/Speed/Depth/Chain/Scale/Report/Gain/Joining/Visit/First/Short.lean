module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.First.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Jet.Short

/-! Specialize the real cylinder and sampling arguments to the same selected short branch and its attraction witnesses. -/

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

open UniqueCFT.Rigidity.Arc (complexSeries)
open Speed.Depth.Radial.Magnetic.Trace (table TableData)
open Calibration.Stationary (Attracts)
open Equator.Rigid (normalizedLaw)
open Chain.Scale.Cap.Physical (Modes)
open scoped Chain.Scale.Nearby

variable {τ : Type} [Fintype τ] {g₁ : τ → (Fin r → ℝ) → ℝ}
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W₀ o₀ η₀)
    {p₁ : Seminorm ℝ (SpinTest 2)} {C : ℝ}
    {Y₁ : ℝ → A × Tag.Bits → Slot.Mass X.F u}
    {C₀ : Letter.Pattern (A × Tag.Bits) → ℝ}
    {T₁ : (Fin r → ℝ) → Chain.Scale.Nearby.TableSpace (A × Tag.Bits)}

variable [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)]

local notation "φ" => fun z : Fin r → ℝ => fun i => g₁ i z
local notation "filt" => 𝓝[Set.ofPred (fun z : Fin r → ℝ => (fun i => g₁ i z) = 0)] 0
local notation "basis" => s.orthonormalBasis.toBasis
local notation "read₀" => rebase Q c T

set_option maxHeartbeats 3100000


include J hμ hf hd hσ hj hB hk hcov hT hs hl hν hS hf₀ hQ hΔ he hi w ht hseed hcub hperiod hroom

theorem FieldPrint.tests (hE : t.gain.Extends a.drift Y θ)
    {r₀ : ℝ} (hu : Bare.Rooted.Stable.ShortBranch X
      (Recovery.Local.Start.initial (X.atWidth θ hθ).h X.c c₁ Δ)
      ((X.atWidth θ hθ).replacement hg sp k) ρ
      (Initial.Orbit.project (bits ρ) (Y₁ Δ)) θ r₀ v.K)
    (hgen : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g₁)
    (han : ∀ i, AnalyticAt ℝ (g₁ i) 0)
    (htab : TableData a.drift
      (MvPowerSeries.subst a.inverse ∘ Letter.Center.Test.words v.estimates s.dynamics.Q) C₀ T₁)
    (had : Initial.Admissible F₀ η₀ (Δ+σ)) (hreg : Meet.Restart.Regular read₀)
    (hY₁ : AnalyticAt ℝ Y₁ Δ) (hσ₀ : 0 < σ) (hpos : 0 < Δ)
    (hcert : ∀ d, |d-Δ| ≤ σ → Initial.Moving.Certified G₀ θ d (Y₁ d) read₀)

    (hconf : ∀ᶠ z in filt, Critical.Interaction.Conformal (V.kernel z) (V.exponent z))
    (hcal : ∀ᶠ z in filt, Spherical.Pressure.Calibrated (normalizedLaw Q) p₁ C (Spherical.Moment.generate (V.kernel z))) :
    Selection.Residue.Prepare.Tests (fun z : Modes v => fun i => g₁ i ((basis).equivFunL z))
      (fun z => Letter.Stationary.FiniteAt v.K read₀
        (Spherical.Moment.generate (V.kernel ((basis).equivFunL z))) (table basis C₀ T₁ z)) := by
  obtain ⟨Θ,inst,S,hη,hm,_,hclear,ho,hrow,U,hU,hat,hst⟩ := hu
  subst θ
  have hp₀ : 0 < u := by linarith only [hroom]
  have hr := (hcert Δ (by simpa only [sub_self,abs_zero] using hσ₀.le)).original
  have hdet := FieldPrint.real_sample t J W₀ hf hd hg hσ hj hB hk hρ S le_rfl hθ ho hm
    hclear hrow hU hp₀ hr hcov hT hs hl hμ hν hS hf₀ hQ hΔ he hi w ht hseed hcub c₁
    hst hperiod hroom
  intro ι₁ _ π hπ hπ₀
  exact FieldPrint.bridge (A := A) (κ := κ) (ι := ι) (κ₀ := κ₀) (τ := τ)
    (V₀ := Y₁ Δ) (Y₁ := Y₁) (g₁ := g₁) (G₀ := G₀) t J W₀ hf hd hg hσ hj hB hk hρ S hθ ho hm hclear hrow hU hp₀
    hcov hs hl V hE hdet hgen han htab had hreg hY₁ hσ₀ hpos hcert hat hconf hcal π hπ hπ₀

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
