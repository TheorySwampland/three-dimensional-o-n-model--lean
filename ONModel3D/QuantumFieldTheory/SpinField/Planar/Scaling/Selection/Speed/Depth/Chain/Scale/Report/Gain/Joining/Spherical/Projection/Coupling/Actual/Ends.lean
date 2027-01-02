module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Installed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Level

/-! Use the fixed terminal price at every depth and recover the true initial
mesh by descending the same measured grid. -/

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

local notation "ev" => even t J
local notation "S₀" => Coupling.sectionMap X sp
local notation "H" => Patch.sizeFee t.frame t.book a.μ a.C M
local notation "hp" => (show (0:ℝ) ≤ 3 by norm_num)
local notation "k₁" => (1+Chamber.reserve X sp hp j ev)


open Chamber (Prepared)
open Pressure.Grid.Actual (Config)

variable {a h j} {r₁ : Cost (1+Chamber.reserve X sp (by norm_num : (0:ℝ) ≤ 3) j (even t J))}
    {P₀ D₁ P₁ ξ D p₀ δ B : ℝ} {m b k n : ℕ}
    {z : Static.Common M b k n (reserve M X) D p₀ δ d a.σ B}
    (u₁ : Installed a h j r₁ P₀ D₁ P₁ ξ m z)
    (t₁ : Grade.Raw t.gain t.book a.μ a.C (bound X) Δ)

local notation "χ" => z.resolution
open Pressure.Convolution.Raw (Priced)
open Atlas (Cell)
include u₁

theorem Installed.endpoints (N : ℕ) :
    Patch.Mesh M a.K ((χ).width (N-N)) ∧
    Priced t₁ M (Cell.center (n := (χ).width (N-N))) (1/(((χ).width (N-N)):ℝ)) Finset.univ B ∧
    Pressure.Grid.Last.price ((χ).width (N-N)) z.plan.ha B = z.plan.W₀ := by
  have hw : (χ).width (N-N) = (χ).N := by
    rw [Nat.sub_self,Atlas.Resolution.width,pow_zero,mul_one]
  rw [hw]
  exact ⟨u₁.mesh,u₁.terminal t₁ Cell.center Finset.univ,z.cost.symm⟩

theorem Installed.initial {i : I} (q₁ : Config X sp M a.K s t₁ (a.v i) m P₀ z.plan)
    (N : ℕ) : Patch.Mesh M a.K ((χ).width N) :=
  q₁.mesh (χ) N (u₁.endpoints t₁ N).1 0

theorem Installed.traversal : z.a.b^a.σ * z.a.ρ^2 ≤ 1/4 := by
  have hb := zero_lt_one.trans z.a.scale
  have hg := Real.rpow_pos_of_pos hb a.σ
  rw [Pressure.Schedule.ρ,z.selected.rate,Real.rpow_neg hb.le,pow_two,
    ← mul_assoc,mul_inv_cancel₀ hg.ne',one_mul,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) u₁.growth

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
