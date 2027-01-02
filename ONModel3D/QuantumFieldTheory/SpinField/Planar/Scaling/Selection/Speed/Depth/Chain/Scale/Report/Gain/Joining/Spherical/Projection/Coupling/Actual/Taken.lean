module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Small

/-! Preserve the original field print and each calibrated chart on the same
window, including the option of choosing all the successive small widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual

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

local notation "R₀" => MvPowerSeries (Fin x.s.rank) ℝ
local notation "small₀" =>
  𝓝[Set.ofPred (fun y : Fin x.s.rank → ℝ => (fun i => r₀.b i y) = 0)] 0

theorem trial_window_chart {u w : ℝ}
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    (hu : 1/3 ≤ u) (hu' : u < 1/2) (hw₀ : 0 < w) (hw₁ : w < u) :
    let a := Mobius.Table.unit/4
    let b := Mobius.Table.unit/2
    ∃ d > (3:ℝ), ∃ P : ℝ, d < P ∧ Supply.Gap σ Q Δ₀ d ∧
    ∃ (_ : FiniteDimensional ℝ (low Q Δ₀ P)) (n l : ℕ)
      (e : OrthonormalBasis (Fin n) ℝ (low Q Δ₀ P))
      (q : OrthonormalBasis (Fin l) ℝ (sector (sp₀).system (sp₀).orthogonal P))
      (c : Fin n → Label a b →₀ ℝ), ∀ᶠ j : ℕ in atTop, 12 ≤ j ∧
      ∃ (v : Fin n → Mobius.Table.Outside →₀ ℝ)
        (t : Grade.Template sp₀ e q x.s.setup.orthonormalBasis a b L.A β₀ j c v
          ((((β₀:ℕ):ℝ)^j)^d / (((β₀:ℕ):ℝ)^j)^3)),
      t.frame.protect ≤ U₀ ∧ Fit {t.frame with protect := U₀} ∧
      2*(16*(t.frame.protect*t.frame.period)) ≤ U₀ ∧ t.PointRows ∧ t.spacious ∧
      ∀ C₀ : ℝ, ∃ (X : Supply (Fin n) Q Δ₀ 3 d u θ₁),
        ∃ (J : Transport t.result.valid t.result.bound t.gain X)
          (kit : Atlas.Column.Kit X.F u Δ₀ θ₁) (c : Atlas.Column.Selected X kit),
        C₀ ≤ X.F.cost ∧ kit.σ = σ ∧ kit.q = w ∧
        ∀ᶠ q : ℕ in atTop, ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
        ∀ᶠ ζ in 𝓝[>] (0:ℝ), ∀ᶠ y in 𝓝[>] (0:ℝ),
          ∃ a : Window t J c small₀ z.V.kernel z.V.exponent,
            a.K = t.frame.period^q ∧ a.σ = ρ ∧ a.ε = ε ∧ a.ζ = ζ ∧ a.μ.val = y/2 ∧
            a.U = U₀ ∧ a.μ.val < ω.outer.val ∧ 32^3 * a.μ.val ≤ ε ∧
            ∃ (D : Module.End R₀ (Fin n → R₀)) (Y : Flow.Family → R₀),
              FieldPrint t x.W D Y ∧ ∀ i, FieldChart t J x.W D Y i a.μ a.x := by
  intro a b
  obtain ⟨d,hd,P,hP,hg,hfin,n,l,e,q,c,hj⟩ := trial x hu hu' hw₀ hw₁
  refine ⟨d,hd,P,hP,hg,hfin,n,l,e,q,c,?_⟩
  filter_upwards [hj] with j hj
  obtain ⟨hl,v,t,h₁,hF,hU,hp',ht,hc⟩ := hj
  refine ⟨hl,v,t,h₁,hF,hU,hp',ht,fun C₀ => ?_⟩
  obtain ⟨X,⟨J⟩,hcost,hw,kit,hσ,hq,⟨c⟩⟩ := hc C₀
  have h := windows z t J c hs h₁ hF hU hl ht hp' hd hg hσ hw
  exact ⟨X,J,kit,c,hcost,hσ,hq,h⟩

theorem trial_window {u w : ℝ}
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    (hu : 1/3 ≤ u) (hu' : u < 1/2) (hw₀ : 0 < w) (hw₁ : w < u) :
    let a := Mobius.Table.unit/4
    let b := Mobius.Table.unit/2
    ∃ d > (3:ℝ), ∃ P : ℝ, d < P ∧ Supply.Gap σ Q Δ₀ d ∧
    ∃ (_ : FiniteDimensional ℝ (low Q Δ₀ P)) (n l : ℕ)
      (e : OrthonormalBasis (Fin n) ℝ (low Q Δ₀ P))
      (q : OrthonormalBasis (Fin l) ℝ (sector (sp₀).system (sp₀).orthogonal P))
      (c : Fin n → Label a b →₀ ℝ), ∀ᶠ j : ℕ in atTop, 12 ≤ j ∧
      ∃ (v : Fin n → Mobius.Table.Outside →₀ ℝ)
        (t : Grade.Template sp₀ e q x.s.setup.orthonormalBasis a b L.A β₀ j c v
          ((((β₀:ℕ):ℝ)^j)^d / (((β₀:ℕ):ℝ)^j)^3)),
      t.frame.protect ≤ U₀ ∧ Fit {t.frame with protect := U₀} ∧
      2*(16*(t.frame.protect*t.frame.period)) ≤ U₀ ∧ t.PointRows ∧ t.spacious ∧
      ∀ C₀ : ℝ, ∃ (X : Supply (Fin n) Q Δ₀ 3 d u θ₁),
        ∃ (J : Transport t.result.valid t.result.bound t.gain X)
          (kit : Atlas.Column.Kit X.F u Δ₀ θ₁) (c : Atlas.Column.Selected X kit),
        C₀ ≤ X.F.cost ∧ kit.σ = σ ∧ kit.q = w ∧
        ∃ (a : Window t J c small₀ z.V.kernel z.V.exponent)
          (D : Module.End R₀ (Fin n → R₀)) (Y : Flow.Family → R₀),
          FieldPrint t x.W D Y ∧ ∀ i, FieldChart t J x.W D Y i a.μ a.x := by
  intro a b
  obtain ⟨d,hd,P,hP,hg,hfin,n,l,e,q,c,hj⟩ :=
    trial_window_chart z hs hu hu' hw₀ hw₁
  refine ⟨d,hd,P,hP,hg,hfin,n,l,e,q,c,?_⟩
  filter_upwards [hj] with j hj
  obtain ⟨hl,v,t,h₁,hF,hU,hp',ht,hc⟩ := hj
  refine ⟨hl,v,t,h₁,hF,hU,hp',ht,fun C₀ => ?_⟩
  obtain ⟨X,J,kit,c,hcost,hσ,hq,h⟩ := hc C₀
  obtain ⟨_,h⟩ := h.exists
  obtain ⟨_,h⟩ := h.exists
  obtain ⟨_,h⟩ := h.exists
  obtain ⟨_,h⟩ := h.exists
  obtain ⟨_,a,_,_,_,_,_,_,_,_,h⟩ := h.exists
  exact ⟨X,J,kit,c,hcost,hσ,hq,a,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual
end
