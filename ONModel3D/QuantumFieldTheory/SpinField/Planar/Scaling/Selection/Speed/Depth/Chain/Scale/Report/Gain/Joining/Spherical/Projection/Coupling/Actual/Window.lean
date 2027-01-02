module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Admissible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Live
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Trail.Rate
import Mathlib.Tactic.Linarith

/-! Pack the stationary measurements before the final registration cost is chosen. -/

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
open Seed.Cap.Occupied.Trail (Suitable)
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

structure Window where
  w : ℕ
  q₀ : ℕ
  σ : ℝ
  U : ℝ
  K : ℝ
  ε : ℝ
  ζ : ℝ
  μ : Wide
  C : ℝ
  B : ℝ
  B' : ℝ
  x : I → Table.Map t.frame.Tone
  v : I → Table.Map X.F.Tone
  full : Full (normalizedKernel Q) Δ
  gap : Supply.Gap kit.σ Q Δ d
  high : 3 < d
  room : Δ + 4*kit.σ ≤ d
  period : X.F.period = (3:ℝ)^w
  scale : K = t.frame.period^q₀
  large : 24 ≤ K
  fit : Fit {t.frame with protect := U}
  protect : t.frame.protect ≤ U
  guard : 2*(16*(t.frame.protect*t.frame.period)) ≤ U
  small : η.val ≤ 1/10
  positive : 0 < μ.val
  wider : μ.val < η.val
  rate : 0 < σ ∧ 6*σ ≤ d-3 ∧ 6*σ ≤ (3+4*kit.σ)-3
  slow : σ ≤ 1/8
  margin : Margin t.frame X.F K kit.σ ε
  doubled : 32^3*(2*ε) ≤ η.val
  integral : ε * gapRate t.frame.ratio.val * 8 * unitVolume < 1/4
  exponent : 0 < ζ
  loss : ζ ≤ ε
  decay : ζ ≤ σ
  paired : Suitable t.frame ζ σ (3*(K/4)) (K/4)
  scalar : 0 < C
  left : 1 ≤ B
  right : 1 ≤ B'
  aligned : v = localTable t J μ ∘ x
  base : Tendsto v f (𝓝 X.base)
  limit : Tendsto δ₀ f (𝓝 Δ)
  observed : ∀ᶠ i in f, δ₀ i ∈ Set.Ioo (0:ℝ) 1 ∧ 2 ≤ 3-δ₀ i ∧
    ∃ b : Grade.Raw t.gain t.book μ C (bound X) Δ, Observed t X (L₀ i) (δ₀ i) (x i) (v i) b
  registration : ∀ C₀ : ℝ, ∃ (M : Model t.frame) (s : Spacing),
    C₀ ≤ M.cost ∧ Registered t c μ C U K ε M s ∧ Priceable t μ M ∧
    Covered t (X := X) μ C U B ζ exponent M ∧ Jointly t (X := X) μ C U B' ζ exponent M

variable {t J c f L₀ δ₀}

theorem Window.suitable (a : Window t J c f L₀ δ₀) {M : Model t.frame} {s : Spacing}
    (h : Registered t c a.μ a.C a.U a.K a.ε M s) :
    Suitable t.frame a.ζ a.σ (3*M.radius) M.radius := by
  have he : M.radius = a.K/4 := by linarith only [h.configured.size]
  rw [he]
  exact a.paired

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
