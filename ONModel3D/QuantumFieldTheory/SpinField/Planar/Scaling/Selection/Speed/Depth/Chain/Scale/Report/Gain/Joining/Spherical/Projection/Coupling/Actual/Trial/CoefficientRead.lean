module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Values

/-! An equality of physical readings along a single stationary curve gives
an equality of every coefficient, including its signed multiple. -/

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

theorem Values.transfer (ht : Tendsto γ (𝓝 0) f) (hθ : M.loss ≤ θ.val)
    (j : ℕ) (v v' : W) (d : ℝ) (hc : Surface.charge θ v' = Surface.charge θ v)
    (he : ∀ (x : ℝ) (b : Grade.Raw t.gain t.book a.μ a.C (bound X) Δ),
      Observed t X (L₀ (γ x)) (δ₀ (γ x)) (a.x (γ x)) (a.v (γ x)) b →
      Mixed.Magnetic.Raw.globalAt b M v.2.val = d * Mixed.Magnetic.Raw.globalAt b M v'.2.val) :
    coeff 0 (w.T θ) j v = d * coeff 0 (w.T θ) j v' := by
  have h₁ := (expands (w.analytic θ)).map (Table.eval v)
  have h₂ := (expands (w.analytic θ)).map (d • Table.eval v')
  refine congrFun (h₁.unique h₂ ?_) j
  have hr : ∀ᶠ x : ℝ in 𝓝 0, |x| < R/2 :=
    continuous_abs.continuousAt.eventually
      (gt_mem_nhds (by rw [abs_zero]; exact half_pos E₁.pos))
  filter_upwards [hr,ht.eventually a.observed] with x hx hb
  obtain ⟨_,_,b,hb⟩ := hb
  change w.T θ (0+x) v = d * w.T θ (0+x) v'
  rw [zero_add]
  apply mul_left_cancel₀ (Surface.charge_pos θ v).ne'
  rw [mul_left_comm,w.actual hx θ hθ hb v,← hc,w.actual hx θ hθ hb v']
  exact he x b hb

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
