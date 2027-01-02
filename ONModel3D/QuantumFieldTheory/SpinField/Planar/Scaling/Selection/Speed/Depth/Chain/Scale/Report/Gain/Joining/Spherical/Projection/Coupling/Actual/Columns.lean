module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Observation

/-! The template itself supplies the two averaged columns and their
reference signs. Repricing preserves the ratio and the endpoint book. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Network Network.Flow
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Calibration.Parent.Seed
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open Critical.Interaction (UnitTwoPoint Kernel)
open Filter
open scoped Classical Topology Ring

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
    {η μ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
theorem columns : Coupling.Tower.Columns sp t.book :=
  ⟨P,e,c₀,d₀,rfl,rfl⟩

include J

theorem even : Coordinate.Even X :=
  Coupling.even sp e (book := t.book) (c := c₀) (c' := d₀)
    rfl rfl X (J.ends.trans t.book_ends)

theorem low_sign (x : Slot.Mass X.F u) :
    X.m.Q (Mark.Orbit.push Mark.negative x) = Coordinate.spin sp p (X.m.Q x) :=
  Coupling.low_sign sp e (book := t.book) (c := c₀) (c' := d₀)
    rfl rfl X (J.ends.trans t.book_ends) x

omit J

open Registration

theorem measured {M : Model t.frame} {K C : ℝ} {s : Spacing} {m b : ℕ}
    (hc : Patch.Raw.Configured M K s t.gain t.book μ C (bound X) Δ)
    (hk : 24 ≤ K) (hg : 64*M.guard ≤ t.frame.ratio.val)
    (he : (b:ℝ) = X.F.ratio.val^(m+1)) :
    ∀ᶠ z in 𝓝 X.base, ∀ (b₀ : Grade.Raw t.gain t.book μ C (bound X) Δ)
      {L : Kernel 2} {δ : ℝ} {x : Table.Map t.frame.Tone}, Observed t X L δ x z b₀ →
        Coupling.Tower.Measurement X sp M K s b₀ z m b := by
  have ht := Coupling.Tower.measured X sp hc hk hg (columns t) he
  filter_upwards [ht] with z hz b₀ L δ x hw
  exact hz b₀ hw.record hw.normalized hw.keeps

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
