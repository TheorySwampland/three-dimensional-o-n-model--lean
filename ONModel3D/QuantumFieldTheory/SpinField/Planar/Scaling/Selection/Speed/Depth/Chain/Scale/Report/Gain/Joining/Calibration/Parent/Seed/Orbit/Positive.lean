module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Stamped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Kernel

/-! Choose one positive chart for all finite price tests and for each real sample of the same stationary series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Critical NonGaussian Stress
open Network.Eliminate (low Label)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Cap.Physical (Layout)
open Precision.Seed.Bare.Rooted (FieldPrint FieldChart finite_chart)
open Precision.Seed.Bare.Rooted.Stable (ReadsFirst)
open scoped Topology

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

variable {κ ι : Type} [Fintype κ] [Fintype ι] [Nonempty κ]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ : ℝ} [FiniteDimensional ℝ (low Q Δ 44)]
    {ν : Collision.State} {S : LatticeFamily} {p₀ : RealTest} {hν : IsFreeBoundaryState betaChi ν}
    {sp : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal 44)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    (L : Layout hν S p₀ sp e q) (s : Chain.Scale.Cap.Physical.Stationary v)
    {σ : ℝ} (W : Fields s.coordinates (Δ+2*σ))
    {η μ θ : Wide} {k : ℕ}
    {κ₁ ι₁ : Type} [Fintype κ₁] [Fintype ι₁]
    [MeasurableSpace κ₁] [DiscreteMeasurableSpace κ₁]
    [MeasurableSpace ι₁] [DiscreteMeasurableSpace ι₁]
    {p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ P)] [FiniteDimensional ℝ (low Q Δ p)]
    {e₁ : OrthonormalBasis κ₁ ℝ (low Q Δ P)}
    {q₁ : OrthonormalBasis ι₁ ℝ (sector sp.system sp.orthogonal P)}
    {r₀ r₁ price : ℝ} {β j : ℕ} {c₀ : κ₁ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ₁ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e₁ q₁ s.setup.orthonormalBasis r₀ r₁ L.A β j c₀ d₀ price)

local notation "R₀" => MvPowerSeries (Fin s.rank) ℝ
local notation "f₀" => Chain.Scale.Cap.Physical.Template.withPoint
  (L.first.template s.setup.orthonormalBasis)

variable (hS : IsRawField S) (hp : p₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S p₀)
    (ha : Selection.Return.Local.Smooth.Available s.setup)
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    (hc : W.seed.Cubic) (hk : 0 < k) (he : width m = (3^L.a)^k)
    (hη : η.val ≤ 1/10) (hr : ReadsFirst L s W η)
    (hβ : β = width m) (ht : t.spacious) (hp₁ : t.PointRows)
    {D : Module.End (MvPowerSeries (Fin s.rank) ℝ) (κ₁ → MvPowerSeries (Fin s.rank) ℝ)}
    {Y : Flow.Family → MvPowerSeries (Fin s.rank) ℝ}
    (hF : FieldPrint t W D Y)


open High (Supply)
open High.Reprice (Transport)
open UniqueCFT.Rigidity.Arc (complexSeries)
open QFTInfra.Foundation

variable {ξ : Wide} {X : Supply κ₁ Q Δ p d u ξ}
    (J : Transport t.result.valid t.result.bound t.gain X)
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W o₀ η₀) {τ : Type} [Fintype τ] {g : τ → (Fin s.rank → ℝ) → ℝ}

include hS hp hQ ha hs hc hk he hη hr hβ ht hp₁ hF in
theorem positive (hm : 0 < μ.val) (hμ : μ.val < η.val)
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin s.rank) (s.coordinates.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    let X₀ := X.atWidth μ (hμ.le.trans hη)
    ∃ x, (∀ n, FieldChart t J W D Y n μ x) ∧
    ∀ γ : ℝ → Fin s.rank → ℝ, γ 0 = 0 → AnalyticAt ℝ γ 0 →
      (x ∘ γ) 0 = t.frame.slice t.gain.sheet μ.width ∧ AnalyticAt ℝ (x ∘ γ) 0 ∧
      let y₀ := J.move ∘ (x ∘ γ)
      y₀ 0 = X₀.base ∧ AnalyticAt ℝ y₀ 0 ∧
    ∀ (I : Type*) (l₀ : Filter I) (z : I → ℝ),
      Tendsto z l₀ (𝓝[≠] 0) →
      (∀ᶠ i in l₀, (fun j => g j (γ (z i))) = 0) →
      ∀ᶠ i in l₀, Nonempty (Token t X₀ (y₀ (z i)) ((x ∘ γ) (z i))
        (V.kernel (γ (z i))) (V.exponent (γ (z i)))) ∧
        Spherical.Moment.Signed (V.kernel (γ (z i))) := by
  intro X₀
  have hE := extend L s W t hS hp hQ ha hs hc hk he hη hr hβ ht hp₁ hF hm hμ
  let J₀ := J.atWidth t.result.solution.steady μ (hμ.le.trans hη)
  obtain ⟨x,hx,hx'⟩ := hE.charts s.coordinates.experiment.zero
  refine ⟨x,?_,?_⟩
  · intro n
    have hfin := finite_chart t J (hx n)
    exact ⟨hfin,fun _ hle => FieldPrint.trace t J W hF hfin hle⟩
  intro γ hγ hγ'
  have h₀ : (x ∘ γ) 0 = t.frame.slice t.gain.sheet μ.width := by
    rw [Function.comp_apply,hγ,(hx 0).base]
  have ha₀ := (hx 0).analytic.comp_of_eq hγ' hγ
  refine ⟨h₀,ha₀,?_,((J.move.analyticAt _).comp ha₀),?_⟩
  · exact (congrArg J₀.move h₀).trans J₀.initial
  intro I l₀ z hz he'
  have hz' : Tendsto (γ ∘ z) l₀ (𝓝 0) := by
    have hu := hγ'.continuousAt.tendsto.comp (hz.mono_right nhdsWithin_le_nhds)
    rwa [hγ] at hu
  have hk' := hz'.eventually (V.conformal hi hg hc s.neutral s.outer s.inner sp.small
    hν hS hp hQ)
  have ht' := stamped t J₀ V hi hg hz' he' ((hk'.and he').mono fun _ hh => hh.1 hh.2)
    hF.dual hF.words (hx 0).analytic hx'
  exact ht'.and (((hz'.eventually (V.signed_kernel hi hg)).and he').mono fun _ hh => hh.1 hh.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
