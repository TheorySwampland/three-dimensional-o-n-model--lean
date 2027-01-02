module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Raw.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Registered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Paired
import Mathlib.Tactic.Linarith

/-! The weak pressure surface has one Taylor family at every admissible
width. Its evaluations agree with the original raw magnetic kernel. -/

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

structure Values where
  T : Wide → ℝ → Table.Map (Surface.State (Cell n) Unit M n)
  analytic : ∀ u, AnalyticAt ℝ (T u) 0
  reads : ∀ (u : Wide), M.loss ≤ u.val →
    Surface.Reads u (T u) 0 (fun _ => 1) (E₁.raw t.book M)
  evaluate : ∀ x : ℝ, |x| < R/2 → ∀ u : Wide, M.loss ≤ u.val → ∀ w,
    Surface.charge u w * T u x w = Surface.Extension.read x (E₁.value t.book M w.2.val)
  series : ∀ u : Wide, M.loss ≤ u.val → ∀ x : ℝ, |x| < R/2 →
    HasSum (fun k => x^k • coeff 0 (T u) k) (T u x) ∧
    Summable (fun k => ‖x^k • coeff 0 (T u) k‖)

variable {a γ E₁ M n} (w : Values a γ E₁ M n)

theorem Values.actual {x : ℝ} (hx : |x| < R/2) (u : Wide) (hu : M.loss ≤ u.val)
    {b : Grade.Raw t.gain t.book a.μ a.C (bound X) Δ}
    (hb : Observed t X (L₀ (γ x)) (δ₀ (γ x)) (a.x (γ x)) (a.v (γ x)) b)
    (y : Surface.State (Cell n) Unit M n) :
    Surface.charge u y * w.T u x y = Mixed.Magnetic.Raw.globalAt b M y.2.val := by
  refine (w.evaluate x hx u hu y).trans ?_
  exact E₁.raw_value t.result.valid.fit b ⟨hb.exponent,hb.sheet,hb.dual⟩
    (by linarith only [hx,E₁.pos]) M y.2.val

theorem Values.scaled (u θ : Wide) (hu : M.loss ≤ u.val) :
    Global.Scaled u θ (fun b => coeff 0 (w.T b)) :=
  Global.scaled w.analytic (fun b h => w.reads b (hu.trans h))

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
