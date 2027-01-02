module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Ray.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Input

/-! Pull back the same multicell price and Gram inverse to every radial
line in a finite-dimensional analytic parameterization. -/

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


open Calibration.Parent.Seed
open Shield.Frontier.Letter.Activation.Record.Arc
open Atlas (Cell)
open Acceleration.Start
variable {t J c f L₀ δ₀} (a : Window t J c f L₀ δ₀)

def Window.dual (a : Window t J c f L₀ δ₀) := Orbit.inverse X ∘ a.v

variable [NormedAddCommGroup I] [NormedSpace ℝ I]

structure Center : Prop where
  base : a.x 0 = t.frame.slice t.gain.sheet a.μ.width
  table : AnalyticAt ℝ a.x 0
  degree : δ₀ 0 = Δ
  exponent : AnalyticAt ℝ δ₀ 0

variable {a} (b : Center a)

include b

theorem Center.original : a.v 0 = X.base := by
  rw [a.aligned,Function.comp_apply,b.base]
  exact local_base t J a.wider.le

theorem Center.dual :
    a.dual 0 =
      (LinearMap.toContinuousLinearMap (Mark.gram t.frame (Grade.law (normalizedKernel Q) Δ)))⁻¹ʳ := by
  rw [Window.dual,Function.comp_apply,b.original]
  exact Orbit.zero_inverse t J a.small

theorem Center.inverse : AnalyticAt ℝ a.dual 0 := by
  refine (Orbit.analytic_inverse X).comp_of_eq ?_ b.original
  rw [a.aligned]
  exact ((localTable t J a.μ).analyticAt _).comp b.table

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (π : V → I) (hπ : AnalyticAt ℝ π 0) (hz : π 0 = 0)

include hπ hz in
theorem Center.disks :
    ∃ R > (0:ℝ), ∀ v : V, ‖v‖ ≤ 1 →
      Nonempty (Surface.Extension.Input t.gain a.μ (fun y : ℝ => a.x (π (y • v)))
        (fun y : ℝ => a.dual (π (y • v))) (fun y : ℝ => δ₀ (π (y • v))) Δ R) :=
  Surface.Extension.Ray.inputs t.gain a.μ (b.table.comp_of_eq hπ hz)
    (b.inverse.comp_of_eq hπ hz) (b.exponent.comp_of_eq hπ hz)
    ((congrArg δ₀ hz).trans b.degree)

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
