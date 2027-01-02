module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Program

/-! A stationary surface is read on a common interval for all unit
directions. Its inverse expansion may be evaluated on every sufficiently
fine refinement of the chosen terminal grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Network Network.Flow
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd (Full)
open Network.Volume (unitVolume)
open Filter
open Registration
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ P d u : ℝ} [FiniteDimensional ℝ (low Q Δ 3)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η : Wide} {X : Supply κ Q Δ 3 d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)
    {kit : Atlas.Column.Kit X.F u Δ η} (c : Atlas.Column.Selected X kit)
    {I : Type} (f : Filter I) (L₀ : I → Kernel 2) (δ₀ : I → ℝ)

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3500000
set_option maxRecDepth 6144


open Atlas (Cell)
open Acceleration.Start
open Pressure.Grid.Actual (Evolution)
variable {t J c L₀ δ₀} [NormedAddCommGroup I] [NormedSpace ℝ I]
    {κ₁ : Type} [Fintype κ₁] {φ : I → κ₁ → ℝ}

def Stationary (a : Window t J c (𝓝[Set.ofPred (fun y => φ y = 0)] 0) L₀ δ₀)
    (M : Model t.frame) (u₀ θ : Wide) : Prop :=
  ∀ n₀ : ℕ, 0 < n₀ → M.radius ≤ (n₀:ℝ) →
  ∀ {ι₀ : Type} [Fintype ι₀] (π : (ι₀ → ℝ) → I), AnalyticAt ℝ π 0 → π 0 = 0 →
    ∃ B ≥ (1:ℝ), ∀ᶠ α : ℝ in 𝓝 0, ∀ v : Experiment.Direction φ π,
      ∀ b : Grade.Raw t.gain t.book a.μ a.C (bound X) Δ,
        Observed t X (L₀ (π (α • v.val))) (δ₀ (π (α • v.val)))
          (a.x (π (α • v.val))) (a.v (π (α • v.val))) b →
        ∀ᶠ n : ℕ in atTop, n₀ ∣ n → ∃ E : Evolution Q M b n u₀ θ B α,
          Global.Seed.Program u₀ θ B E.L (1/(n₀:ℝ)) (3*M.radius)

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
