module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Substitute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Physical

/-! Instantiate the exterior update with the actual signed channel, its physical fields and the two-width chart. -/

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
    {m : ℕ} {v : Letter.Packet.Field.Model Q Δ m A} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (W : Fields a α)

open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic.Recovery.Full.Step (Control)
open Letter.Period.Magnetic.Recovery.Local.Link (physical)
open Letter.Packet.Field.Symmetry (Compatible)

variable {M n j k : ℕ} {σ : ℝ}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ}
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone}

theorem FieldChart.control (W₀ : Fields a (Δ+2*σ)) (hf : FieldPrint t W₀ D Y)
    (hc : FieldChart t J W₀ D Y M μ x)
    (hd : 3 ≤ d) (hg : Supply.Gap σ Q Δ d) (ht : Δ+2*σ ≤ 3)
    (hw : μ.val ≤ θ.val) (hθ : θ.val ≤ 1/10) (hk : 0 < k)
    (hj : 0 < j) (hr : X.F.ratio.val^j = (width m:ℝ))
    (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    {Θ : Type} [Fintype Θ] (S : Letter.Period.Magnetic.Report.Step X.F u Δ σ m A Θ)
    (he : S.η = θ) (ho : S.op = (X.atWidth θ hθ).replacement hg sp k)
    (hb : 1 < S.clearance) (hs : S.weights.Realizes v.K S.mark S.r)
    (hm : ∀ V : A → Slot.Mass X.F u, Initial.Orbit.project v.U.letter V = V →
      Mark.Orbit.project (Letter.Period.Magnetic.Report.colors S.mark V) = Report.colors S.mark V) :
    Letter.Period.Magnetic.Recovery.Full.Step.Control S v.K v.U.letter hn ψ X.o (X.F.widen μ.val θ.val ∘ (J.move ∘ x)) := by
  subst θ
  let H := X.atWidth S.η hθ
  obtain ⟨ha,h₀,hR⟩ := FieldChart.substitute t J W₀ hc hd hg ht hw hθ hk hj hr hn ψ
  let D₀ := Letter.Period.Magnetic.Recovery.Local.Link.physical t J W₀ hn ψ hf hc.1 hw H.h
  have hk' : Compatible v.U.letter v.K := by
    intro g w i c
    rw [← v.sites g]
    exact v.U.rule g w i c
  refine ⟨hk',hs,hm,hb,ha,?_,?_,D₀.invariant,D₀.signed,_,H.h,?_⟩
  · rw [ho]; exact h₀
  · rw [ho]; rfl
  · rw [ho]; exact hR

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
