module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.FieldChart

/-! The ordinary measured fields supply all the data at order zero.
The same dual and series work at any requested higher order as soon
as the strictly lower response equations are known. -/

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

local notation "R" => MvPowerSeries (Fin r) ℝ

def FieldFamily : Prop :=
  ∃ (D : Module.End R (κ → R)) (Y : Flow.Family → R), FieldPrint t W D Y ∧
    (∀ μ : Wide, 0 < μ.val → μ.val ≤ 1/10 → ∃ x, FieldChart t J W D Y 0 μ x) ∧
    ∀ M : ℕ, (let _ : Nonempty κ := t.nonempty
      ∀ n < M, ∃ H, Joint.Arc.Bare t.result.solution a.drift a.inverse Y n H) →
    ∀ μ : Wide, 0 < μ.val → μ.val ≤ 1/10 → ∃ x, FieldChart t J W D Y M μ x

theorem field_family : FieldFamily t J W := by
  obtain ⟨D,Y,h⟩ := field_print t W
  refine ⟨D,Y,h,?_,?_⟩
  · exact fun _ hm hu => FieldPrint.chart t J W h 0 (fun n hn => (Nat.not_lt_zero n hn).elim) hm hu
  exact fun M hd _ hm hu => FieldPrint.chart t J W h M hd hm hu

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
