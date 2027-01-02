module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Threshold
import Mathlib.Tactic.Linarith

/-! Preserve all sufficiently small rates and widths when taking a common stationary window. -/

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

theorem windows (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    (hu : t.frame.protect ≤ U₀) (hF : Fit {t.frame with protect := U₀})
    (hU : 2*(16*(t.frame.protect*t.frame.period)) ≤ U₀)
    (hj : 12 ≤ j) (ht : t.spacious) (hp₁ : t.PointRows)
    (hd : 3 < d) (hg : Supply.Gap σ Q Δ₀ d) (hk : kit.σ = σ)
    (hw₀ : X.F.period = (3:ℝ)^(L.a*k)) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ᶠ ζ in 𝓝[>] (0:ℝ), ∀ᶠ y in 𝓝[>] (0:ℝ),
      ∃ a : Window t J c small₀ z.V.kernel z.V.exponent,
        a.K = t.frame.period^q ∧ a.σ = ρ ∧ a.ε = ε ∧ a.ζ = ζ ∧ a.μ.val = y/2 ∧
        a.U = U₀ ∧ a.μ.val < ω.outer.val ∧ 32^3 * a.μ.val ≤ ε ∧
        ∃ (D : Module.End R₀ (Fin n → R₀)) (Y : Flow.Family → R₀),
          FieldPrint t x.W D Y ∧ ∀ i, FieldChart t J x.W D Y i a.μ a.x := by
  obtain ⟨_,_,hf⟩ := Speed.Depth.Radial.Magnetic.Spin.measured hν hS hp hw hQ
  have hη := ω.positive.trans x.wider
  have hh : 0 < kit.σ := x.positive.trans_eq hk.symm
  have hg' : Supply.Gap kit.σ Q Δ₀ d := by rw [hk]; exact hg
  have hr : Δ₀+4*kit.σ ≤ d := by rw [hk]; linarith only [x.gap,hd]
  filter_upwards [scale t.frame] with q hq
  filter_upwards [threshold hd hh] with ρ hρ
  filter_upwards [losses t.frame X.F (t.frame.period^q) hh hη] with ε hε
  obtain ⟨δ,hδ,h₁⟩ := Seed.Cap.Occupied.Trail.suitable t.frame
    (3*(t.frame.period^q/4)) (t.frame.period^q/4) hρ.1.1
  filter_upwards [rates hρ.1.1 hε.1.positive,
    (eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds] with ζ hζ h₂
  have ht₀ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh₀ := (ht₀.div_const 2).const_mul (32^3:ℝ)
  rw [zero_div,mul_zero] at hh₀
  filter_upwards [branch z t J c hs hu hF hU hj ht hp₁ hq hε.1 hζ.1 hζ.2.2,
    hh₀.eventually_le_const hε.1.positive] with y hy hy₀
  obtain ⟨μ,hy',hμ,hm,C,hC,⟨b⟩,B,hB,B',hB',h⟩ := hy
  exact ⟨⟨L.a*k,q,ρ,U₀,t.frame.period^q,ε,ζ,μ,C,B,B',b.table,localTable t J μ ∘ b.table,
    hf,hg',hd,hr,hw₀,rfl,hq,hF,hu,hU,hθ,hμ,hm.trans x.wider,hρ.1,hρ.2,hε.1,hε.2.1,hε.2.2,
    hζ.1,hζ.2.2,hζ.2.1,h₁ ζ ⟨hζ.1,h₂⟩,hC,hB,hB',rfl,b.base,b.exponent,b.observed,h⟩,
    rfl,rfl,rfl,rfl,hy',rfl,hm,(by rw [hy']; exact hy₀),b.D,b.Y,b.printed,b.chart⟩

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
