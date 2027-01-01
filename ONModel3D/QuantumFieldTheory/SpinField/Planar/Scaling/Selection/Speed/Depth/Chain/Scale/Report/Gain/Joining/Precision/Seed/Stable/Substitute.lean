module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.FieldChart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Jet.Fields

/-! The same finite chart gives the full high-panel substitution at every allowed jet order. -/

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
open Letter.Period.Magnetic.Recovery (exteriorRead)

private theorem reframe {κ₀ B : Type} [Fintype κ₀] [CommRing B] [Algebra ℝ B]
    {F G : Network.Flow.Frame κ₀} {L : Mark.Space B →ₗ[B] B}
    {D : Module.End B (κ₀ → B)} {b : Mark.Book κ₀} {V : Flow.Family → B}
    (hp : F.period = G.period) (hl : F.long = G.long)
    (ha : F.protect = G.protect) (he : F.ends = G.ends)
    (h : b.Printed L D G V) :
    Mark.gram F L = Mark.gram G L ∧ b.Printed L D F V := by
  cases F
  cases G
  dsimp only at hp hl ha he
  subst_vars
  exact ⟨rfl,h⟩

variable {M n j k : ℕ} {σ : ℝ}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ}
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone}

theorem FieldChart.substitute (W₀ : Fields a (Δ+2*σ)) (hc : FieldChart t J W₀ D Y M μ x)
    (hd : 3 ≤ d) (hg : Supply.Gap σ Q Δ d) (ht : Δ+2*σ ≤ 3)
    (hw : μ.val ≤ θ.val) (hθ : θ.val ≤ 1/10) (hk : 0 < k)
    (hj : 0 < j) (hr : X.F.ratio.val^j = (width m:ℝ))
    (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) :
    let H := X.atWidth θ hθ
    let ζ := X.F.widen μ.val θ.val ∘ (J.move ∘ x)
    AnalyticAt ℝ ζ 0 ∧ ζ 0 = X.F.slice X.o θ.width ∧
      Letter.Period.Magnetic.Recovery.Full.Substitute hn ψ (H.replacement hg sp k) ζ H.h
        (exteriorRead hn ψ H.h.fit.one H.h.upper θ H.o ζ) := by
  intro H ζ
  have hs := hc.1.strong θ hw
  have ha : AnalyticAt ℝ ζ 0 := by
    rw [show ζ = _ from hc.1.moved θ hw]
    exact (J.move.analyticAt _).comp hs.analytic
  have hb : ζ 0 = X.F.slice X.o θ.width := by
    rw [show ζ = _ from hc.1.moved θ hw,Function.comp_apply,hs.base]
    exact J.initialAt t.result.solution.steady θ
  obtain ⟨hz,_,hp⟩ := hc.2 θ hw
  obtain ⟨hgram,hprinted⟩ := reframe J.period J.long J.protect J.ends hp
  have hm : Mark.Orbit.Invariant t.book (Letter.Period.Separated.Quotient a.drift M) :=
    Mark.Orbit.invariant sp.system sp.orthogonal e _ d₀ c₀ rfl rfl
  refine ⟨ha,hb,H.field_substitute (D := D) hd W₀ hg ht sp hn ψ ha hb
    (J.ends.trans t.book_ends) hm ?_ ?_ hj (j := 1) ?_ hk⟩
  · exact fun z => by
      change Mark.gram X.F _ _ = _
      rw [hgram,hz]
  · rw [← J.price] at hprinted
    exact hprinted
  · rw [pow_one]
    exact hr

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
