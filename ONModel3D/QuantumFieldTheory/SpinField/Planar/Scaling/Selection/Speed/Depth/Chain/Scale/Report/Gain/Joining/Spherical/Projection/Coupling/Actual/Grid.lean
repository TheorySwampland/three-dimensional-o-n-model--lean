module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.OnGrid

/-! Choose one grid while retaining the small-radius and large-cost quantifiers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual

open Network Network.Flow
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Calibration.Parent.Seed
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open Critical.Interaction (UnitTwoPoint Kernel)
open Filter
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3900000
set_option maxRecDepth 4096

open Registration
open Pressure.Convolution.Raw (Priced)
open Footprint (SeedPair)
open Mixed.Magnetic (mark width)

variable {U K ε C : ℝ}
    {kit : Atlas.Column.Kit X.F u Δ η} (c : Atlas.Column.Selected X kit)

open Chamber (Stride Prepared)
open Projection.Tower (Cost)

variable [FiniteDimensional ℝ (low Q Δ Δ)] {M : Model t.frame} {s : Spacing}
    {σ θ : ℝ} {w : ℕ} (h : Registered t c μ C U K ε M s)
    (hp : 0 ≤ p) (j : SeedPair M sp c (128*K)⁻¹)
    {I : Type*} {f : Filter I}
    {x : I → Table.Map t.frame.Tone} {v : I → Table.Map X.F.Tone}
    {L₀ : I → Kernel 2} {δ₀ : I → ℝ}

local notation "N" => ((3:ℕ)^(w*X.F.long))
local notation "ev" => even t J
local notation "S₀" => Coupling.sectionMap X sp
local notation "H" => Patch.sizeFee t.frame t.book μ C M
local notation "k₁" => (1+Chamber.reserve X sp hp j ev)

open Pressure.Grid.Actual (reserve)

theorem grids {q₀ : ℕ} (hK : K = t.frame.period^q₀) (hd : 3 < d) (hu : p ≤ 3) (hΔ : Δ ≤ p)
    (hg : Supply.Gap θ Q Δ d) (hγ : Δ+4*θ ≤ d)
    (hσ : 0 < σ ∧ 6*σ ≤ d-3 ∧ 6*σ ≤ (3+4*θ)-3)
    (hs : σ ≤ 1/8) (hw : X.F.period = (3:ℝ)^w)
    (hv : Tendsto v f (𝓝 X.base))
    (hr : ∀ᶠ i in f, ∃ b : Grade.Raw t.gain t.book μ C (bound X) Δ,
      Observed t X (L₀ i) (δ₀ i) (x i) (v i) b) :
    ∃ P₀ D p₀ : ℝ, Coupling.price X S₀ M K H s P₀ ≤ D ∧
      ∀ᶠ k : ℕ in atTop, ∃ δ ≥ (0:ℝ), ∃ r : Cost k₁, ∀ ξ > (0:ℝ), ∀ᶠ m : ℕ in atTop,
        Static.Ready M (N^(m+1)) k (reserve M X) D p₀ δ d σ ∧
        Stride r (N^(m+1)) M.exponent p₀ D δ K σ d ∧
        Stride r (N^(m+1)) M.exponent p₀ D δ K σ (3+4*θ) ∧
        ∀ᶠ l : ℕ in atTop, Patch.Mesh M K (β^l) ∧ M.radius ≤ ((β^l:ℕ):ℝ) ∧
        ∃ B ≥ (0:ℝ), PricedAt t (X := X) μ C M (β^l) B ∧ ∃ Z ≥ (0:ℝ),
        ∀ᶠ R in 𝓝[>] (0:ℝ), 0 < R ∧ ∃ pad : ℕ, ∀ᶠ C' : ℝ in atTop, 2 ≤ C' ∧
        ∀ D' eps : ℝ, 0 < eps →
        ∃ z : Static.Common M (N^(m+1)) k (β^l) (reserve M X) D p₀ δ d σ B,
          z.Z = Z ∧ z.pad = pad ∧ z.a.r = R ∧ z.P.C = C' ∧ z.a.D = D' ∧ z.a.ε ≤ eps ∧
          OnGrid t J c h hp j f x v L₀ δ₀ r θ P₀ ξ m z := by
  obtain ⟨P₀,D,p₀,hD,hk⟩ := charged t J c h hp j hd hu hΔ hg hγ hσ hs hw hv hr
  refine ⟨P₀,D,p₀,hD,?_⟩
  filter_upwards [hk] with k hk
  obtain ⟨δ,hδ,r,hm⟩ := hk
  refine ⟨δ,hδ,r,fun ξ hξ => ?_⟩
  filter_upwards [hm ξ hξ] with m hm
  obtain ⟨ha,h₁,h₂,hq⟩ := hm
  refine ⟨ha,h₁,h₂,?_⟩
  filter_upwards [Registered.terminal t c h hK] with l hl
  obtain ⟨hm,hR,B,hB,hv⟩ := hl
  obtain ⟨Z,hZ,hs⟩ := ha.range hm.pos hB
  refine ⟨hm,hR,B,hB,hv,Z,hZ,?_⟩
  filter_upwards [hs] with R hR'
  obtain ⟨hR',pad,hC⟩ := hR'
  refine ⟨hR',pad,?_⟩
  filter_upwards [hC] with C' hC
  refine ⟨hC.1,fun D' eps hε => ?_⟩
  obtain ⟨z,he,hp',hr',hc',hd',he'⟩ := hC.2 D' eps hε
  refine ⟨z,he,hp',hr',hc',hd',he',hm,hR,hv,?_,?_,fun e he => ?_⟩
  · rw [z.selected.rate]
    exact h₁
  · rw [z.selected.rate]
    exact h₂
  filter_upwards [hq e he] with i hi
  obtain ⟨b,hb,hw,w,hw'⟩ := hi
  exact ⟨b,hb,hw,z.config w (Actual.even t J) le_rfl hw.window hD,hw'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual
end
