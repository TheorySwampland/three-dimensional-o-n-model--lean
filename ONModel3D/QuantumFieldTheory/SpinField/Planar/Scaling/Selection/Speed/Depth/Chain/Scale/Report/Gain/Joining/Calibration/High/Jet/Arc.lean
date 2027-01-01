module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Jet.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Jet.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.UpgradeRead

/-! Normalize one ordinary solution from the higher-priced table, using adjacent jet orders. -/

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

open Letter.Period.Magnetic.Recovery (Agreement observed lower_agreement)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open Letter.Period.Magnetic.Germ (specialize)

variable {μ θ ω : Wide} (g : Letter.Pattern A → Table.Map X.F.Tone → ℝ)
    (hf : FieldPrint t W D Y)
    (h : ∀ M x, FieldChart t J W D Y (M+1) μ x → FieldChart t J W D Y M μ x →
      let ζ := X.F.widen μ.val θ.val ∘ (J.move ∘ x)
      ∀ n, n ≤ M → ∀ (ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1))
        (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n),
      (∀ f, specialize φ f = Jet.project n (specialize ψ f)) → Agreement a g ζ φ →
      ∀ i (L : Module.Dual ℝ (Jet ℂ n)),
        L (RealJet.dot n (ψ (a.eval (M+1) (Letter.Center.Test.words v.estimates s.dynamics.Q i)))) =
          L (RealJet.dot n (ψ (read a.drift (M+1) (observed g ζ i)))))

include h hf

theorem FieldPrint.rises (M : ℕ) (x : (Fin r → ℝ) → Table.Map t.frame.Tone)
    (hc : FieldChart t J W D Y M μ x) :
    Rises a g M (X.F.widen μ.val θ.val ∘ (J.move ∘ x)) := by
  cases M with
  | zero => intro n hn; omega
  | succ M =>
    intro n hn ψ he
    have hn' : n ≤ M := Nat.le_of_succ_le_succ hn
    obtain ⟨φ,hφ⟩ := Joint.Arc.reindex a.experiment.zero hn' ((Nat.le_succ n).trans hn)
      ((RealJet.project n).comp ψ)
    have hm : ∀ f, specialize φ f = Jet.project n (specialize ψ f) := hφ
    exact h M x hc (FieldChart.restrict_order t J W hf hc (Nat.le_succ M)) n hn' ψ φ hm
      (lower_agreement a g M _ ψ φ hm he)

theorem FieldPrint.ordinary_reads (hw : μ.val ≤ θ.val)
    (ht : Real.log t.gain.a ≤ μ.val - ω.val)
    (h₀ : ∀ i, g i (X.F.slice X.o θ.width) = Letter.frequency v.q i)
    (hg : ∀ i, AnalyticAt ℝ (g i) (X.F.slice X.o θ.width)) :
    ∃ L, AnalyticAt ℝ L (t.frame.slice t.result.table ω.width) ∧
      Joint.Arc.Reads a.drift t.result.table Y ω L :=
  t.gain.upgrade_reads ω μ ht t.result.solution.steady
    (FieldPrint.reads t J W g hw h₀ hf (FieldPrint.rises t J W g hf h) hg)

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
