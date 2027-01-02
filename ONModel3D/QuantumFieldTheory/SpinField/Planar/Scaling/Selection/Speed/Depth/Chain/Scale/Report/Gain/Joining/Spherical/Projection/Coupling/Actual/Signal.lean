module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Motion.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control.Initial
import Mathlib.Tactic.Positivity

/-! Choose one odd motion estimate, amplitude, and reconstruction tolerance
before the width and the number of layers. -/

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

open Chamber (Stride)
open Projection.Tower (Cost)
open Pressure.Grid.Actual (reserve)

variable {t J c f L₀ δ₀} (a : Window t J c f L₀ δ₀)
  {M : Model t.frame} {s : Spacing}
  (h : Registered t c a.μ a.C a.U a.K a.ε M s)

local notation "S₀" => (Coupling.sectionMap X sp)
local notation "τ₀" => (X.m.a*X.F.ratio.val^3)

theorem Window.signal (s : Spacing) (M : Model t.frame) (P₀ D : ℝ) :
    ∃ D₁ : ℝ, Pressure.Hard.Control.Odd X sp D₁ ∧ ∃ P₁ > (0:ℝ), D * Pressure.Hard.Control.price M ≤ P₁ ∧
    ∀ᶠ ξ in 𝓝[>] (0:ℝ), 0 < ξ ∧
      Pressure.Hard.Control.Small (Pressure.Hard.Control.motionFee X (Coupling.coefficient X S₀ M a.K
        (Patch.sizeFee t.frame t.book a.μ a.C M) s P₀) D₁)
        ((‖Stream.coordinate X.m‖ * Patch.capCost M a.K τ₀
          (Patch.sizeFee t.frame t.book a.μ a.C M) s) * Pressure.Hard.Control.price M) P₁ ξ := by
  obtain ⟨D₁,_,h₁⟩ := Coupling.Motion.bound sp X a.full
  let H₀ := Patch.sizeFee t.frame t.book a.μ a.C M
  let V₀ := Pressure.Hard.Control.motionFee X (Coupling.coefficient X S₀ M a.K H₀ s P₀) D₁
  let Z := (‖Stream.coordinate X.m‖ * Patch.capCost M a.K τ₀ H₀ s) * Pressure.Hard.Control.price M
  have hV : 1 ≤ V₀ := Pressure.Hard.Control.motionFee.one X _ _
  have hτ : 0 < τ₀ := mul_pos X.m.positive (pow_pos X.F.ratio.property _)
  have hc : 0 ≤ Patch.capCost M a.K τ₀ H₀ s :=
    mul_nonneg (Patch.ceiling_nonneg _ _ _ (show 0 ≤ H₀ from abs_nonneg _))
      (tsum_nonneg fun j => (Arm.budget_pos M hτ j).le)
  have hZ : 0 ≤ Z := mul_nonneg (mul_nonneg (norm_nonneg (Stream.coordinate X.m)) hc) (Pressure.Hard.Control.price_pos M).le
  let P₁ := max 1 (max (D * Pressure.Hard.Control.price M) (4*V₀*Z))
  have hP : 0 < P₁ := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨D₁,h₁,P₁,hP,(le_max_left ..).trans (le_max_right ..),?_⟩
  filter_upwards [Pressure.Hard.Control.eventually_small hV] with ξ hξ
  exact ⟨hξ.1,hV,hZ,hP.le,hξ.1.le,hξ.2,(le_max_right ..).trans (le_max_right ..)⟩

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
