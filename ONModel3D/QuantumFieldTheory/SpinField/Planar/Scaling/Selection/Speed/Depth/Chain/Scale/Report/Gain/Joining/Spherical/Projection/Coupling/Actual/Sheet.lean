module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Raw.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Cell
import Mathlib.Tactic.Positivity

/-! The same real analytic table supplies both the spherical sheet
and its repriced local counterpart. Their inverse and measured exponent
are read from the local table, so all prices are uniform. -/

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

include J in
theorem ratio : t.frame.ratio.val = X.F.ratio.val := by
  change t.frame.period^t.frame.long = X.F.period^X.F.long
  rw [J.long,J.period]

def localTable (μ : Wide) : Table.Map t.frame.Tone →L[ℝ] Table.Map X.F.Tone :=
  (X.F.widen μ.val η.val).comp J.move

theorem local_base (hw : μ.val ≤ η.val) :
    localTable t J μ (t.frame.slice t.gain.sheet μ.width) = X.base := by
  rw [localTable,ContinuousLinearMap.comp_apply,J.initialAt t.result.solution.steady μ,
    X.F.slice_widen X.stable μ η hw]
  rfl

theorem local_tendsto {I : Type*} {f : Filter I} {x : I → Table.Map t.frame.Tone}
    (hw : μ.val ≤ η.val) (hx : Tendsto x f (𝓝 (t.frame.slice t.gain.sheet μ.width))) :
    Tendsto (localTable t J μ ∘ x) f (𝓝 X.base) := by
  rw [← local_base t J hw]
  exact ((localTable t J μ).continuous.tendsto _).comp hx

def bound (X : Supply κ Q Δ p d u η) := ‖Orbit.inverse X X.base‖+1

theorem bound_pos (X : Supply κ Q Δ p d u η) : 0 < bound X := by
  unfold bound
  positivity

theorem entry (X : Supply κ Q Δ p d u η) :
    ∀ᶠ v in 𝓝 X.base, ∀ {μ : Wide} {C A : ℝ} (w : Grade.Raw t.gain t.book μ C A Δ), Coupling.Raw.Record X w v →
      ∀ i j, |Mark.Book.entry w.D i j| ≤ bound X := by
  filter_upwards [Unroll.inverse X,Orbit.inverse_bound X] with v hv hb μ C A w hw
  have he : (Orbit.inverse X v).toLinearMap = w.D :=
    LinearMap.ext fun z => hv hw.stamp z
  rw [← he]
  exact hb

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
