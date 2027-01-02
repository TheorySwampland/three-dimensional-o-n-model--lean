module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Installed

/-! Choose the pressure and one-leg constants in a common order before
specializing the trial, retaining all sufficiently large depths. -/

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


theorem Window.available :
    ∃ P₀ D p₀ : ℝ, Coupling.price X S₀ M a.K H s P₀ ≤ D ∧
    ∃ D₁ : ℝ, ∃ P₁ > (0:ℝ),
      ∀ᶠ k : ℕ in atTop, ∃ δ ≥ (0:ℝ), ∃ r : Cost k₁,
      ∀ᶠ ξ in 𝓝[>] (0:ℝ), 0 < ξ ∧ ∀ᶠ m : ℕ in atTop,
        4 ≤ ((N^(m+1):ℕ):ℝ)^a.σ ∧
        Static.Ready M (N^(m+1)) k (reserve M X) D p₀ δ d a.σ ∧
        Stride r (N^(m+1)) M.exponent p₀ D δ a.K a.σ d ∧
        Stride r (N^(m+1)) M.exponent p₀ D δ a.K a.σ (3+4*kit.σ) ∧
        ∀ᶠ l : ℕ in atTop, Patch.Mesh M a.K (β^l) ∧ M.radius ≤ ((β^l:ℕ):ℝ) ∧
        ∃ B ≥ (0:ℝ), PricedAt t (X := X) a.μ a.C M (β^l) B ∧ ∃ Z ≥ (0:ℝ),
        ∀ᶠ R in 𝓝[>] (0:ℝ), 0 < R ∧ ∃ pad : ℕ, ∀ᶠ C' : ℝ in atTop, 2 ≤ C' ∧
        ∀ eps > (0:ℝ),
        ∃ z : Static.Common M (N^(m+1)) k (β^l) (reserve M X) D p₀ δ d a.σ B,
          z.Z = Z ∧ z.pad = pad ∧ z.a.r = R ∧ z.P.C = C' ∧ z.a.ε ≤ eps ∧
          Installed a h j r P₀ D₁ P₁ ξ m z := by
  obtain ⟨P₀,D,p₀,hD,hk⟩ := a.grids h j
  obtain ⟨D₁,P₁,hP,hξ⟩ := a.source h P₀ D
  refine ⟨P₀,D,p₀,hD,D₁,P₁,hP,?_⟩
  filter_upwards [hk] with k hk
  obtain ⟨δ,hδ,r,hm⟩ := hk
  refine ⟨δ,hδ,r,?_⟩
  filter_upwards [hξ] with ξ hξ
  refine ⟨hξ.1,?_⟩
  filter_upwards [hm ξ hξ.1,hξ.2] with m hm h₀
  obtain ⟨hr,h₁,h₂,hl⟩ := hm
  refine ⟨h₀.1,hr,h₁,h₂,?_⟩
  filter_upwards [hl] with l hl
  obtain ⟨hg,ha,B,hB,hb,Z,hZ,hR⟩ := hl
  refine ⟨hg,ha,B,hB,hb,Z,hZ,?_⟩
  filter_upwards [hR] with R hR
  obtain ⟨hR,pad,hC⟩ := hR
  refine ⟨hR,pad,?_⟩
  filter_upwards [hC] with C' hC
  refine ⟨hC.1,fun eps he => ?_⟩
  obtain ⟨z,hz,hp',hr',hc,hd,he',hgrid⟩ := hC.2 1 eps he
  refine ⟨z,hz,hp',hr',hc,he',hgrid,hd,hC.1.trans_eq hc.symm,?_,h₀.2 hgrid⟩
  rw [z.selected.scale]
  exact h₀.1

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
