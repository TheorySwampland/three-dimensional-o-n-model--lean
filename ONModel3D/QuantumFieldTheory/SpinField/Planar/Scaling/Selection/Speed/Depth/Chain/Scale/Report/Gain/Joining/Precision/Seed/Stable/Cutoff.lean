module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Decay

/-! At a positive width the physical jet determines a marked sheet.
Its price agrees with that of the high operator and its center is
the prescribed slice, even after widening the input chart. -/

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


open Letter.Period.Magnetic.Recovery (Values)
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open Calibration.High.Circle (measured_cubic)

variable {n M : ℕ} {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ}
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone}

theorem FieldPrint.cutoff (hf : FieldPrint t W D Y) (hd : 3 < d)
    (hx : FiniteChart t J a.drift Y M μ x)
    (hw : μ.val ≤ θ.val) (hθ : θ.val ≤ 1/10)
    (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) :
    let Z := X.atWidth θ hθ
    let y := X.F.widen μ.val θ.val ∘ (J.move ∘ x)
    ∃ (R : ℕ → Values n (Slot.Mass X.F u) →L[ℝ] Values n (Slot.Mass X.F u))
      (l : List ℝ) (C b : ℝ), 0 ≤ C ∧
      Recovery.Seed.SpectrumBound Z.h
        (Recovery.exteriorRead hn ψ Z.h.fit.one Z.h.upper θ X.o y) R l C b := by
  intro Z y
  let B := Letter.Period.Magnetic.Recovery.Local.Link.physical t J W hn ψ hf hx hw Z.h
  have h₀ : y 0 = Z.base := by
    unfold y
    rw [hx.moved θ hw, Function.comp_apply, (hx.strong θ hw).base]
    exact J.initialAt t.result.solution.steady θ
  have hr : B.rate = Z.m.a := by
    change 1 * t.gain.a = X.m.a
    exact (one_mul _).trans J.price.symm
  obtain ⟨R,b,hb,C,hC,hR,l,hl,hkill⟩ :=
    measured_cubic Z B sp hd a.experiment.zero h₀ hr
  exact ⟨R,l,C,b⁻¹,hC,Recovery.Seed.decay (r := Z.h) hn ψ X.o B.analytic
    hb.1 hb.2 hR hl hkill⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
