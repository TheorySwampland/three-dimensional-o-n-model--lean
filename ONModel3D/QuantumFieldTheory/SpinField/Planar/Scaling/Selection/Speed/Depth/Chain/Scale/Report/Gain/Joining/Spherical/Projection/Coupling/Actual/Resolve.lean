module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Grid
import Mathlib.Tactic.Linarith

/-! Install all measured grids in the window after choosing its registration cost. -/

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

variable [FiniteDimensional ℝ (low Q Δ Δ)]
  {t J c f L₀ δ₀} (a : Window t J c f L₀ δ₀)
  {M : Model t.frame} {s : Spacing}
  (h : Registered t c a.μ a.C a.U a.K a.ε M s)
  (j : Footprint.SeedPair M sp c (128*a.K)⁻¹)

local notation "N" => ((3:ℕ)^(a.w*X.F.long))
local notation "ev" => even t J
local notation "S₀" => Coupling.sectionMap X sp
local notation "H" => Patch.sizeFee t.frame t.book a.μ a.C M
local notation "hp" => (show (0:ℝ) ≤ 3 by norm_num)
local notation "k₁" => (1+Chamber.reserve X sp hp j ev)

theorem Window.grids :
    ∃ P₀ D p₀ : ℝ, Coupling.price X S₀ M a.K H s P₀ ≤ D ∧
      ∀ᶠ k : ℕ in atTop, ∃ δ ≥ (0:ℝ), ∃ r : Cost k₁, ∀ ξ > (0:ℝ), ∀ᶠ m : ℕ in atTop,
        Static.Ready M (N^(m+1)) k (reserve M X) D p₀ δ d a.σ ∧
        Stride r (N^(m+1)) M.exponent p₀ D δ a.K a.σ d ∧
        Stride r (N^(m+1)) M.exponent p₀ D δ a.K a.σ (3+4*kit.σ) ∧
        ∀ᶠ l : ℕ in atTop, Patch.Mesh M a.K (β^l) ∧ M.radius ≤ ((β^l:ℕ):ℝ) ∧
        ∃ B ≥ (0:ℝ), PricedAt t (X := X) a.μ a.C M (β^l) B ∧ ∃ Z ≥ (0:ℝ),
        ∀ᶠ R in 𝓝[>] (0:ℝ), 0 < R ∧ ∃ pad : ℕ, ∀ᶠ C' : ℝ in atTop, 2 ≤ C' ∧
        ∀ D' eps : ℝ, 0 < eps →
        ∃ z : Static.Common M (N^(m+1)) k (β^l) (reserve M X) D p₀ δ d a.σ B,
          z.Z = Z ∧ z.pad = pad ∧ z.a.r = R ∧ z.P.C = C' ∧ z.a.D = D' ∧ z.a.ε ≤ eps ∧
          OnGrid t J c h hp j f a.x a.v L₀ δ₀ r kit.σ P₀ ξ m z := by
  exact Actual.grids t J c h hp j a.scale a.high le_rfl (by linarith only [sp.small])
    a.gap a.room a.rate a.slow a.period a.base (a.observed.mono fun _ h => h.2.2)

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
