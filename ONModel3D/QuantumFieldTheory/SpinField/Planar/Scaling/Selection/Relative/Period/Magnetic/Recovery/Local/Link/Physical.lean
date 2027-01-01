module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.FieldChart


/-! Use the actual high sheet at the chosen width. The movement of the finite chart is shared with the stationary trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link

open Critical Network Network.Flow
open Speed.Depth.Chain.Scale.Report.Gain.Joining
open Precision.Seed.Bare.Rooted
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open scoped Classical Topology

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



variable {M n : ℕ} {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → (MvPowerSeries (Fin r) ℝ))} {Y : Flow.Family → (MvPowerSeries (Fin r) ℝ)}
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone}

def physical (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (hf : FieldPrint t W D Y) (hx : FiniteChart t J a.drift Y M μ x)
    (hw : μ.val ≤ θ.val) (h : Flow.Slot.Room X.F u θ (X.F.ratio.val^3)) :
    Sheet hn ψ h X.o (X.F.widen μ.val θ.val ∘ (J.move ∘ x)) := by
  have hs := hx.strong θ hw
  have hr : Same t.frame X.F := ⟨J.period.symm,J.long.symm,J.protect.symm,J.ends.symm⟩
  have h₀ : Flow.Slot.Room t.frame u θ (X.F.ratio.val^3) := by
    rw [← hr.ratio]
    exact t.room X.h.lower X.h.upper h.width
  let ξ := t.frame.widen μ.val θ.val ∘ x
  have ha : AnalyticAt ℝ (t.gain.down ∘ ξ) 0 :=
    (t.gain.down.analyticAt _).comp hs.analytic
  let S := realize W (o := t.result.table) hn ψ h₀ (t.placement u X.h.lower)
    (Mark.Orbit.invariant sp.system sp.orthogonal e (Jet ℂ n) d₀ c₀ rfl rfl)
    t.book_ends hf.dual hf.words ha hs.ordinary
  refine S.transport hr h X.c t.gain.a t.gain.one ?_ ?_
  · rw [hx.moved θ hw]
    exact (J.move.analyticAt _).comp hs.analytic
  rw [hx.moved θ hw]
  exact J.diagram_recovered (trace hn ψ) t.result.solution.steady θ hs.analytic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link
end
