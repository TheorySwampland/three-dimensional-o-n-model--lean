module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.CoefficientRead
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Area

/-! A mirror changes neither the charge nor the coefficients of a physical reading. -/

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

variable {R : ℝ} (γ : ℝ → I)
    (E₁ : Surface.Extension.Input t.gain a.μ (a.x ∘ γ) (a.dual ∘ γ) (δ₀ ∘ γ) Δ R)
    (M : Model t.frame) (n : ℕ)

variable {a γ E₁ M n} (w : Values a γ E₁ M n)

variable {θ : Wide}
local notation "W" => Surface.State (Cell n) Unit M n
local notation "D" => (1/(n:ℝ))

theorem Values.turn (ht : Tendsto γ (𝓝 0) f) (hθ : M.loss ≤ θ.val)
    (hm : M.radius*D ≤ 1) (j : ℕ) (v v' : W) (he : v.2.val.mirror = v'.2.val) :
    coeff 0 (w.T θ) j v = coeff 0 (w.T θ) j v' := by
  have hc : Surface.charge θ v' = Surface.charge θ v := by
    change Surface.price M D θ v'.2.val = Surface.price M D θ v.2.val
    rw [← he]
    simp only [Surface.price,Surface.size,Model.extent,Reflected.marks,Reflected.gap]
    rfl
  rw [← one_mul (coeff 0 (w.T θ) j v')]
  refine w.transfer ht hθ j v v' 1 hc ?_
  intro x b _
  rw [one_mul,← he]
  exact (Mixed.Magnetic.Raw.globalAt_mirror t.result.valid.fit t.book_ends
    (Calibration.Symmetry.Cube.coherent t) b v.2.property
    (fun i => (Mixed.Pocket.radius_bound v.2.property i).trans hm)).symm

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
