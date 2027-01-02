module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Matched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Sheet

/-! Read the pressure branch on the original sheet, before any use of positivity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Filter Network Network.Flow Critical NonGaussian Stress MeasureTheory
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Equator.Law (dimension)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Ladder (tri width_tri)
open Chain.Scale.Cap.Physical (Layout CutWidths)
open Chain.Lookup.Symmetry.Interval.Leg (MeasuredTrial)
open scoped Topology Classical

set_option maxHeartbeats 4200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

variable {ν : Collision.State} {S : LatticeFamily} {ψ : RealTest} {Q : FieldLaw 2}
    {κ ι : Type} [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : ψ ≠ 0}
    {hQ : Q ∈ clusterLaws ν S ψ} {hw : Equator.Rigid.Measured ν S ψ}
    [FiniteDimensional ℝ (low Q (dimension ψ Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension ψ Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Chain.Scale.Cap.Physical.Layout hν S ψ (Spectrum.measured hν hS hp hw hQ) E q₀}
    {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : Chain.Scale.Cap.Physical.CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}
    [FiniteDimensional ℝ (low Q (dimension ψ Q) 3)]
    (x : Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k)

local notation "Δ₀" => dimension ψ Q
local notation "sp₀" => Spectrum.measured hν hS hp hw hQ
local notation "β₀" => width (tri (L.a*k))
local notation "U₀" => (32 * (L.A * ((width (tri (L.a*k))):ℝ)))

open Precision.Seed.Bare.Rooted (FieldPrint FieldChart)

variable {x} {a₀ : x.Session} {r₀ : a₀.Record} (z : r₀.Sheet)
    {n l j : ℕ} {P d u a b cost : ℝ} [FiniteDimensional ℝ (low Q (dimension ψ Q) P)]
    {e₁ : OrthonormalBasis (Fin n) ℝ (low Q (dimension ψ Q) P)}
    {q₁ : OrthonormalBasis (Fin l) ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal P)}
    {c₀ : Fin n → Label a b →₀ ℝ} {d₀ : Fin n → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template (Spectrum.measured hν hS hp hw hQ) e₁ q₁ x.s.setup.orthonormalBasis
      a b L.A (width (tri (L.a*k))) j c₀ d₀ cost)
    {X : Supply (Fin n) Q (dimension ψ Q) 3 d u θ₁}
    (J : Transport t.result.valid t.result.bound t.gain X)
    {kit : Atlas.Column.Kit X.F u (dimension ψ Q) θ₁} (c : Atlas.Column.Selected X kit)

local notation "I₀" => (Fin x.s.rank → ℝ)
local notation "R₀" => MvPowerSeries (Fin x.s.rank) ℝ
local notation "small₀" =>
  𝓝[Set.ofPred (fun y : Fin x.s.rank → ℝ => (fun i => r₀.b i y) = 0)] 0

structure Branch (μ : Wide) (C : ℝ) where
  D : Module.End R₀ (Fin n → R₀)
  Y : Flow.Family → R₀
  table : I₀ → Table.Map t.frame.Tone
  printed : FieldPrint t x.W D Y
  chart : ∀ i, FieldChart t J x.W D Y i μ table
  base : Tendsto (localTable t J μ ∘ table) small₀ (𝓝 X.base)
  exponent : Tendsto z.V.exponent small₀ (𝓝 Δ₀)
  observed : ∀ᶠ y in small₀, z.V.exponent y ∈ Set.Ioo (0:ℝ) 1 ∧ 2 ≤ 3-z.V.exponent y ∧
    ∃ b : Grade.Raw t.gain t.book μ C (bound X) Δ₀,
      Observed t X (z.V.kernel y) (z.V.exponent y) (table y) (localTable t J μ (table y)) b

theorem branch {K ε ζ : ℝ} (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    (hu : t.frame.protect ≤ U₀) (hF : Fit {t.frame with protect := U₀})
    (hU : 2*(16*(t.frame.protect*t.frame.period)) ≤ U₀)
    (hj : 12 ≤ j) (ht : t.spacious) (hp₁ : t.PointRows)
    (hK : 24 ≤ K) (hm : Margin t.frame X.F K kit.σ ε) (hζ : 0 < ζ) (hζ' : ζ ≤ ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ μ : Wide, μ.val = a/2 ∧ 0 < μ.val ∧ μ.val < ω.outer.val ∧
      ∃ C > (0:ℝ), Nonempty (Branch z t J μ C) ∧
      ∃ B ≥ (1:ℝ), ∃ B' ≥ (1:ℝ), ∀ C₀ : ℝ,
        ∃ (M : Registration.Model t.frame) (s : Spacing),
          C₀ ≤ M.cost ∧ Registered t c μ C U₀ K ε M s ∧ Priceable t μ M ∧
          Covered t (X := X) μ C U₀ B ζ hζ M ∧ Jointly t (X := X) μ C U₀ B' ζ hζ M := by
  have he := z.V.analytic_height.continuousAt.tendsto
  rw [z.V.at_zero] at he
  have h₀ := matched L x.s x.W t hS hp hQ x.smooth hs x.cubic x.index x.width_eq
    ω.small x.first rfl ht hp₁ J z.V c hu hF hU hj hK hm hζ hζ' x.wider.le
    ω.positive r₀.generates r₀.analytic
  filter_upwards [h₀] with y hy
  obtain ⟨μ,hy',hμ,hμ',D,Y,f,hf,ht,hb,C,hC,hv,hp⟩ := hy
  exact ⟨μ,hy',hμ,hμ',C,hC,⟨⟨D,Y,f,hf,ht,hb,he.mono_left nhdsWithin_le_nhds,hv⟩⟩,hp⟩

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
