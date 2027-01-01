module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.FieldChart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Order

/-! Pull the measured cylinder detector to any smaller positive width on the same graded sheet. -/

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
    {η : Wide} {X : Supply κ Q Δ p d u η}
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


variable {M n j k : ℕ} {σ : ℝ}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ}

open Letter.Period.Magnetic.Germ (sample)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open Letter.Period.Magnetic.Recovery (Rises)

variable (μ θ : Wide)

def carry : Table.Map t.frame.Tone →L[ℝ] Table.Map X.F.Tone :=
  (X.F.widen μ.val θ.val).comp J.move

variable {μ θ}

theorem carry_base (hw : μ.val ≤ θ.val) :
    carry t J μ θ (t.frame.slice t.gain.sheet μ.width) = X.F.slice X.o θ.width := by
  rw [carry,ContinuousLinearMap.comp_apply,J.initialAt t.result.solution.steady,
    X.F.slice_widen X.stable μ θ hw]

variable (g : Letter.Pattern A → Table.Map X.F.Tone → ℝ)
    (hw : μ.val ≤ θ.val) (h₀ : ∀ i, g i (X.F.slice X.o θ.width) = Letter.frequency v.q i)
    (hf : FieldPrint t W D Y)
    (hr : ∀ M x, FieldChart t J W D Y M μ x →
      Rises a g M (X.F.widen μ.val θ.val ∘ (J.move ∘ x)))

include hf hr h₀ hw in
theorem FieldPrint.detector :
    Cylinder.Sampled a t.gain.sheet (t.gain.raised Y) μ (fun i => g i ∘ carry t J μ θ) := by
  intro k f ha hb hs i
  have hc := finite_chart t J (chart_print (a := t.gain) (μ := μ) ha hb hs)
  have hl : FieldChart t J W D Y k μ f :=
    ⟨hc,fun _ h => FieldPrint.trace t J W hf hc h⟩
  exact (hr k f hl).pattern (fun j => by
    change g j (carry t J μ θ (f 0)) = _
    rw [hb,carry_base t J hw,h₀]) i

include hf hr h₀ hw in
theorem FieldPrint.reads (hg : ∀ i, AnalyticAt ℝ (g i) (X.F.slice X.o θ.width)) :
    ∃ L, AnalyticAt ℝ L (t.frame.slice t.gain.sheet μ.width) ∧
      Joint.Arc.Reads a.drift t.gain.sheet (t.gain.raised Y) μ L := by
  refine ⟨_, (FieldPrint.detector t J W g hw h₀ hf hr).track ?_⟩
  exact fun i => (hg i).comp_of_eq ((carry t J μ θ).analyticAt _) (carry_base t J hw)

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
