module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Source

/-! Retain the occupied traversal and the measured source on one registered grid.
The observation and both signed preparations refer to the same raw sample. -/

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
  (j : Footprint.SeedPair M sp c (128*a.K)⁻¹)

local notation "N" => ((3:ℕ)^(a.w*X.F.long))
local notation "ev" => even t J
local notation "S₀" => Coupling.sectionMap X sp
local notation "H" => Patch.sizeFee t.frame t.book a.μ a.C M
local notation "hp" => (show (0:ℝ) ≤ 3 by norm_num)
local notation "k₁" => (1+Chamber.reserve X sp hp j ev)


open Chamber (Prepared)
open Pressure.Grid.Actual (Config)

structure Installed (r : Cost k₁) (P₀ D₁ P₁ ξ : ℝ) (m : ℕ)
    {b k n : ℕ} {D p₀ δ B : ℝ} (z : Static.Common M b k n (reserve M X) D p₀ δ d a.σ B) :
    Prop extends OnGrid t J c h hp j f a.x a.v L₀ δ₀ r kit.σ P₀ ξ m z where
  unit : z.a.D = 1
  cost : 2 ≤ z.P.C
  growth : 4 ≤ z.a.b^a.σ
  measures : ∀ e > (0:ℝ), ∀ᶠ i in f, δ₀ i ∈ Set.Ioo (0:ℝ) 1 ∧ 2 ≤ 3-δ₀ i ∧
    ∃ b : Grade.Raw t.gain t.book a.μ a.C (bound X) Δ,
      Observed t X (L₀ i) (δ₀ i) (a.x i) (a.v i) b ∧
      Prepared X sp hp j ev h.configured.geometry h.configured.size s H
        r kit.σ P₀ z.resolution.b m (a.v i) e ∧
      ∃ q : Config X sp M a.K s b (a.v i) m P₀ z.plan, q.Charge D₁ P₁ ξ

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
